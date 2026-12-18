# push.ps —— 把本地 dev 分支推送到 GitHub
#
# 用法：
#   1. 把 GitHub Personal Access Token 存成同目录下的 token.txt（只有一行，不要有空格或引号）
#   2. 在 PowerShell 里运行：  .\_push\push.ps
#
# 参数：
#   -Branch <name>   要推送的分支，默认 dev
#   -TokenFile <path>  令牌文件，默认同目录 token.txt
#   -DryRun          只做检查，不真正推送
#
# 安全说明：
#   * 令牌只在本进程内存中使用，不会写进 .git/config、不会出现在命令行回显里
#   * 输出里出现的令牌一律替换为 ***
#   * token.txt 已被 .gitignore 排除，不会被提交
#
# 为什么带令牌的 URL 不走 gitconfig 里的 ghproxy 代理：
#   全局配置里有一条 url."https://ghproxy.net/https://github.com/".insteadOf = "https://github.com/"，
#   但它只匹配以 https://github.com/ 开头的地址。带令牌的地址是 https://TOKEN@github.com/...，
#   前缀不匹配，因此不会被改写，直连 GitHub。

param(
    [string]$TokenFile = (Join-Path $PSScriptRoot 'token.txt'),
    [string]$Branch = 'dev',
    [switch]$DryRun
)

$ErrorActionPreference = 'Stop'

# ---------- 常量 ----------
$RepoRoot = Split-Path -Parent $PSScriptRoot
$Owner    = 'liuxudong8'
$Repo     = 'liuxudong'
$GitExe   = 'E:\Lean\git\cmd\git.exe'
if (-not (Test-Path $GitExe)) { $GitExe = 'git' }

function Mask([string]$s) {
    if ([string]::IsNullOrEmpty($s)) { return $s }
    if ($s.Length -le 10) { return '***' }
    return $s.Substring(0, 4) + '***' + $s.Substring($s.Length - 4)
}

Write-Host ''
Write-Host '==== 推送 dev 分支到 GitHub ====' -ForegroundColor Cyan
Write-Host "  仓库目录 : $RepoRoot"
Write-Host "  目标分支 : $Branch"
Write-Host "  远端仓库 : $Owner/$Repo"
Write-Host ''

# ---------- 1. 读令牌 ----------
if (-not (Test-Path $TokenFile)) {
    Write-Host "[失败] 找不到令牌文件：$TokenFile" -ForegroundColor Red
    Write-Host '       请把 Personal Access Token 存成 token.txt 放在 _push 目录下（一行，无空格、无引号）。'
    exit 1
}

$token = (Get-Content -LiteralPath $TokenFile -Raw).Trim()
# 容忍误加的引号、Bearer 前缀、换行
$token = $token -replace '^["'']', '' -replace '["'']$', ''
$token = $token -replace '^(Bearer|token)\s+', ''

if ([string]::IsNullOrWhiteSpace($token)) {
    Write-Host "[失败] token.txt 是空的。" -ForegroundColor Red
    exit 1
}
if ($token -match '\s') {
    Write-Host "[失败] 令牌里含空白字符，请确认只有一行且没有多余空格。" -ForegroundColor Red
    exit 1
}

Write-Host "  令牌读取 : $(Mask $token)  (长度 $($token.Length))"

# 粗校验：GitHub 令牌常见前缀
if ($token -notmatch '^(gh[pousr]_|github_pat_)') {
    Write-Host '  [提示] 令牌前缀不像 GitHub PAT（通常以 ghp_ / gho_ / ghu_ / ghs_ / github_pat_ 开头），继续尝试。' -ForegroundColor Yellow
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

# ---------- 2. 本地状态检查 ----------
Set-Location $RepoRoot

$curBranch = (& $GitExe rev-parse --abbrev-ref HEAD 2>&1).Trim()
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

$headSha    = (& $GitExe rev-parse --short HEAD 2>&1).Trim()
$headMsg    = (& $GitExe log -1 --pretty=format:'%s' 2>&1)
Write-Host "  HEAD     : $headSha  $headMsg"

# ---------- 3. 探测远端是否已有该分支 ----------
$authUrl = "https://$token@github.com/$Owner/$Repo.git"
$remoteRef = (& $GitExe ls-remote --heads $authUrl $Branch 2>&1)
$remoteExists = ($LASTEXITCODE -eq 0) -and ($remoteRef -notmatch '^\s*$')

if ($LASTEXITCODE -ne 0) {
    Write-Host ''
    Write-Host "[失败] 连不上远端或令牌无效。" -ForegroundColor Red
    ($remoteRef | Select-Object -First 3) | ForEach-Object { Write-Host "        $($_ -replace [regex]::Escape($token), '***')" }
    Write-Host ''
    Write-Host '  排查顺序：'
    Write-Host '   1) 令牌是否有 repo 写权限（classic PAT 勾选 repo；fine-grained 需选该仓库的 Contents: Read and write）'
    Write-Host '   2) 令牌是否过期'
    Write-Host '   3) 网络能否直连 github.com'
    exit 1
}

if ($remoteExists) {
    $remoteSha = ($remoteRef -split '\s+')[0]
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
$pushOut = & $GitExe push --progress $authUrl "$Branch`:$Branch" 2>&1
$pushRc  = $LASTEXITCODE
$sw.Stop()

$pushOut | ForEach-Object { "        $($_ -replace [regex]::Escape($token), '***')" }

Write-Host ''
if ($pushRc -eq 0) {
    Write-Host "[成功] $Branch 已推送，用时 $([math]::Round($sw.Elapsed.TotalSeconds,1)) 秒。" -ForegroundColor Green
    Write-Host ''
    Write-Host "  查看：https://github.com/$Owner/$Repo/tree/$Branch"
} else {
    Write-Host "[失败] 推送返回码 $pushRc" -ForegroundColor Red
    Write-Host ''
    Write-Host '  常见原因：'
    Write-Host '   * 403：令牌缺 repo 写权限'
    Write-Host '   * 401：令牌错误或已吊销'
    Write-Host '   * 远端有本地没有的提交：需要先 pull --rebase'
    Write-Host '   * RPC failed / early EOF：网络中断，重跑本脚本即可（已推的对象会复用）'
    exit $pushRc
}

# ---------- 5. 推送后核对 ----------
Write-Host ''
Write-Host '  核对远端 ...'
$after = (& $GitExe ls-remote --heads $authUrl $Branch 2>&1)
if ($after -match '^([0-9a-f]{40})') {
    $afterSha = $Matches[1]
    $localSha = (& $GitExe rev-parse $Branch 2>&1).Trim()
    if ($afterSha -eq $localSha) {
        Write-Host "  [一致] 远端 $Branch = $($afterSha.Substring(0,7))" -ForegroundColor Green
    } else {
        Write-Host "  [不一致] 远端 $($afterSha.Substring(0,7)) / 本地 $($localSha.Substring(0,7))" -ForegroundColor Yellow
    }
}

Write-Host ''
Write-Host '完成。' -ForegroundColor Cyan
