# push.ps1 —— 把本地分支推送到 GitHub
#
# 支持两种凭据模式，按 remote 地址自动识别：
#
#   SSH 模式      remote 形如 git@github.com:owner/repo.git
#                 依赖 ~/.ssh 下的密钥。本机用的是 id_ed25519_github，
#                 由 ~/.ssh/config 里的 Host github.com 段指定。
#                 不需要 token.txt，什么都不用准备。
#
#   HTTPS 模式    remote 形如 https://github.com/owner/repo.git
#                 需要把 Personal Access Token 存成同目录 token.txt（一行，无空格无引号）。
#
# 用法：
#   .\_push\push.ps1                  推 dev
#   .\_push\push.ps1 -DryRun          只检查不推
#   .\_push\push.ps1 -Branch main     推别的分支
#
# 安全说明：
#   * 令牌只在进程内存里用，不写进 .git/config，不出现在命令行回显里
#   * 输出里出现的令牌一律替换成 ***
#   * token.txt 已被 .gitignore 排除，不会提交
#
# 关于 gitconfig 里的 ghproxy 代理：
#   全局配置有 url."https://ghproxy.net/https://github.com/".insteadOf = "https://github.com/"，
#   只匹配以 https://github.com/ 开头的地址。SSH 地址，以及带令牌的
#   https://TOKEN@github.com/ 形式，前缀都不匹配，因此不会被改写。

param(
    [string]$TokenFile = (Join-Path $PSScriptRoot 'token.txt'),
    [string]$Branch = 'dev',
    [switch]$DryRun
)

# 注意：不能用 'Stop'。Windows PowerShell 5.1 里原生命令往 stderr 写东西时，
# 在 Stop 模式下会抛 NativeCommandError 直接终止脚本，后面的 $LASTEXITCODE 分诊根本走不到。
# git 的错误信息本来就该落到 stderr 由我们自己的逻辑处理，所以这里统一用 Continue，
# 关键处手动检查 $LASTEXITCODE。
$ErrorActionPreference = 'Continue'

# ---------- 常量 ----------
$RepoRoot = Split-Path -Parent $PSScriptRoot
$Owner    = 'liuxudong8'
$Repo     = 'liuxudong'
$GitExe   = 'E:\Lean\git\cmd\git.exe'
if (-not (Test-Path $GitExe)) { $GitExe = 'git' }

function Mask([string]$s) {
    if ([string]::IsNullOrEmpty($s)) { return '' }
    if ($s.Length -le 10) { return '***' }
    return $s.Substring(0, 4) + '***' + $s.Substring($s.Length - 4)
}

function Purge([string]$text, [string]$secret) {
    if ([string]::IsNullOrEmpty($secret)) { return $text }
    return $text -replace [regex]::Escape($secret), '***'
}

Write-Host ''
Write-Host '==== 推送分支到 GitHub ====' -ForegroundColor Cyan
Write-Host "  仓库目录 : $RepoRoot"
Write-Host "  目标分支 : $Branch"
Write-Host "  远端仓库 : $Owner/$Repo"

Set-Location $RepoRoot

# ---------- 1. 判断凭据模式 ----------
$remoteUrl = (& $GitExe remote get-url origin 2>&1 | Out-String).Trim()
$useSSH = $remoteUrl -match '^(git@|ssh://)'
Write-Host "  远端地址 : $remoteUrl"

$token = $null
$pushUrl = $remoteUrl

if ($useSSH) {
    Write-Host '  凭据模式 : SSH（用 ~/.ssh 下的密钥，无需令牌）' -ForegroundColor Green
    $sshKey = Join-Path $env:USERPROFILE '.ssh\id_ed25519_github'
    if (Test-Path $sshKey) { Write-Host "  SSH 密钥 : $sshKey" }
} else {
    Write-Host '  凭据模式 : HTTPS（需要 Personal Access Token）' -ForegroundColor Yellow

    if (-not (Test-Path $TokenFile)) {
        Write-Host "[失败] 找不到令牌文件：$TokenFile" -ForegroundColor Red
        Write-Host '       把 Personal Access Token 存成 token.txt 放在 _push 目录下（一行，无空格无引号）。'
        Write-Host '       或者改用 SSH，只需一条命令：'
        Write-Host "         git remote set-url origin git@github.com:$Owner/$Repo.git"
        exit 1
    }

    $token = (Get-Content -LiteralPath $TokenFile -Raw).Trim()
    # 容忍误加的引号、Bearer 前缀、多余换行
    $token = $token -replace '^["'']', '' -replace '["'']$', ''
    $token = $token -replace '^(Bearer|token)\s+', ''

    if ([string]::IsNullOrWhiteSpace($token)) {
        Write-Host '[失败] token.txt 是空的。' -ForegroundColor Red
        exit 1
    }
    if ($token -match '\s') {
        Write-Host '[失败] 令牌里含空白字符，请确认只有一行且没有多余空格。' -ForegroundColor Red
        exit 1
    }

    Write-Host "  令牌读取 : $(Mask $token)  (长度 $($token.Length))"

    if ($token -notmatch '^(gh[pousr]_|github_pat_)') {
        Write-Host '  [提示] 令牌前缀不像 GitHub PAT（常见 ghp_ / gho_ / ghu_ / ghs_ / github_pat_），继续尝试。' -ForegroundColor Yellow
    }

    # 令牌有效性校验
    # 注意：公开仓库的 ls-remote 不需要认证，不能用它判断令牌好坏，必须显式问 API。
    try {
        [Net.ServicePointManager]::SecurityProtocol = [Net.SecurityProtocolType]::Tls12
        $apiUser = Invoke-RestMethod -Uri 'https://api.github.com/user' `
            -Headers @{ Authorization = "Bearer $token"; 'User-Agent' = 'push-helper' } `
            -TimeoutSec 25 -ErrorAction Stop
        Write-Host "  令牌身份 : $($apiUser.login)  (校验 OK)" -ForegroundColor Green
    } catch {
        $msg = $_.Exception.Message
        if ($msg -match '401|Unauthorized') {
            Write-Host '  [失败] 令牌无效或已过期（GitHub 返回 401）。' -ForegroundColor Red
            exit 1
        }
        Write-Host "  [提示] 无法连 api.github.com 校验令牌（$msg）。" -ForegroundColor Yellow
        Write-Host '         继续尝试推送，真正的问题会在推送时暴露。'
    }

    $pushUrl = "https://$token@github.com/$Owner/$Repo.git"
}

Write-Host ''

# ---------- 2. 本地状态检查 ----------
$curBranch = (& $GitExe rev-parse --abbrev-ref HEAD 2>&1 | Out-String).Trim()
if ($curBranch -ne $Branch) {
    Write-Host "  当前在 $curBranch，切换到 $Branch ..."
    & $GitExe checkout $Branch 2>&1 | Out-Null
    if ($LASTEXITCODE -ne 0) {
        Write-Host "[失败] 切不到 $Branch 分支。" -ForegroundColor Red
        exit 1
    }
}

$dirty = @(& $GitExe status --porcelain 2>&1)
if ($dirty.Count -gt 0) {
    Write-Host "  [提示] 工作区有 $($dirty.Count) 项未提交改动，它们不会被这次推送带走。" -ForegroundColor Yellow
    $dirty | Select-Object -First 5 | ForEach-Object { Write-Host "         $_" }
}

$headSha = (& $GitExe rev-parse --short HEAD 2>&1 | Out-String).Trim()
$headMsg = (& $GitExe log -1 --pretty=format:'%s' 2>&1)
Write-Host "  HEAD     : $headSha  $headMsg"

# ---------- 3. 探测远端是否已有该分支 ----------
# stderr 直接写进临时文件，避免被 PowerShell 包成 NativeCommandError 记录污染输出
$errFile = [IO.Path]::GetTempFileName()
$remoteRef = (& $GitExe ls-remote --heads $pushUrl $Branch 2>$errFile | Out-String)
$rc = $LASTEXITCODE
$errText = ''
if (Test-Path $errFile) {
    $errText = (Get-Content -LiteralPath $errFile -Raw)
    Remove-Item -LiteralPath $errFile -Force
}
if ([string]::IsNullOrWhiteSpace($remoteRef) -and $errText) { $remoteRef = $errText }

if ($rc -ne 0) {
    Write-Host ''
    Write-Host '[失败] 连不上远端，或凭据无效。' -ForegroundColor Red
    ($remoteRef -split "`n" |
        Where-Object { $_ -match '\S' -and $_ -notmatch '^At .*char:\d+' -and $_ -notmatch '^\s*\+ ' -and $_ -notmatch '^git\.exe\s*:\s*$' } |
        Select-Object -First 4) |
        ForEach-Object { Write-Host "        $(Purge $_ $token)" }
    Write-Host ''
    Write-Host '  排查顺序：'
    if ($useSSH) {
        Write-Host '   1) 公钥是否已加到 GitHub（Settings → SSH and GPG keys → New SSH key）'
        Write-Host '   2) 本机公钥 : Get-Content "$env:USERPROFILE\.ssh\id_ed25519_github.pub"'
        Write-Host '   3) 连通自检 : ssh -T git@github.com'
    } else {
        Write-Host '   1) 令牌是否有 repo 写权限（classic 勾 repo；fine-grained 选该仓库 Contents: Read and write）'
        Write-Host '   2) 令牌是否过期'
        Write-Host '   3) 网络能否直连 github.com'
    }
    exit 1
}

$remoteExists = $remoteRef -match '[0-9a-f]{40}'
if ($remoteExists) {
    $remoteSha = ([regex]::Match($remoteRef, '([0-9a-f]{40})')).Groups[1].Value
    Write-Host "  远端已有 : $Branch @ $($remoteSha.Substring(0,7))" -ForegroundColor Yellow
} else {
    Write-Host '  远端尚无该分支，将新建。' -ForegroundColor Green
}

# ---------- 4. 推送 ----------
if ($DryRun) {
    Write-Host ''
    Write-Host '[DryRun] 检查全部通过，未真正推送。' -ForegroundColor Cyan
    exit 0
}

Write-Host ''
Write-Host '  正在推送 ...' -ForegroundColor Cyan

$sw = [System.Diagnostics.Stopwatch]::StartNew()
$env:GIT_SSH_COMMAND = 'ssh -o BatchMode=yes -o StrictHostKeyChecking=accept-new'
$pushOut = & $GitExe push --progress $pushUrl "$Branch`:$Branch" 2>&1
$pushRc  = $LASTEXITCODE
$sw.Stop()

$pushOut | ForEach-Object { Write-Host "        $(Purge $_ $token)" }

Write-Host ''
if ($pushRc -eq 0) {
    Write-Host "[成功] $Branch 已推送，用时 $([math]::Round($sw.Elapsed.TotalSeconds,1)) 秒。" -ForegroundColor Green
    Write-Host ''
    Write-Host "  查看：https://github.com/$Owner/$Repo/tree/$Branch"
} else {
    Write-Host "[失败] 推送返回码 $pushRc" -ForegroundColor Red
    Write-Host ''
    Write-Host '  常见原因：'
    if ($useSSH) {
        Write-Host '   * Permission denied (publickey)：公钥没加到 GitHub，或 config 指错了密钥'
        Write-Host '   * 远端有本地没有的提交：需要先 git pull --rebase'
    } else {
        Write-Host '   * 403：令牌缺 repo 写权限'
        Write-Host '   * 401：令牌错误或已吊销'
    }
    Write-Host '   * RPC failed / early EOF：网络中断，重跑本脚本即可（已推的对象会复用）'
    exit $pushRc
}

# ---------- 5. 推送后核对 ----------
Write-Host ''
Write-Host '  核对远端 ...'
$after = (& $GitExe ls-remote --heads $pushUrl $Branch 2>&1 | Out-String)
$m = [regex]::Match($after, '([0-9a-f]{40})')
if ($m.Success) {
    $afterSha = $m.Groups[1].Value
    $localSha = (& $GitExe rev-parse $Branch 2>&1 | Out-String).Trim()
    if ($afterSha -eq $localSha) {
        Write-Host "  [一致] 远端 $Branch = $($afterSha.Substring(0,7))" -ForegroundColor Green
    } else {
        Write-Host "  [不一致] 远端 $($afterSha.Substring(0,7)) / 本地 $($localSha.Substring(0,7))" -ForegroundColor Yellow
    }
}

Write-Host ''
Write-Host '完成。' -ForegroundColor Cyan
