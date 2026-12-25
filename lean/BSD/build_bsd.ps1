# build_bsd.ps1 - topologically compile all modules under c:\proj2\BSD
# root (cwd) = c:\proj2 ; library oleans taken from c:\proj (mathlib + OrderPreservingBijection)
# outputs .olean to c:\proj2\BSD\.lake\build\lib\lean
param(
    [string]$Root = 'c:\proj2',
    [string]$Sub = 'BSD',
    [string]$LeanExe = 'C:\Users\shtcl\.elan\bin\lean.exe',
    [switch]$IncludeProbes
)

$ErrorActionPreference = 'Stop'
$subDir = Join-Path $Root $Sub
$outDir = Join-Path $subDir '.lake\build\lib\lean'
$logFile = Join-Path $subDir 'build_bsd_log.txt'

# assemble LEAN_PATH: proj build lib + mathlib lib + packages libs + BSD olean outdir
$pkgs = @()
Get-ChildItem 'c:\proj\.lake\packages' -Directory -ErrorAction SilentlyContinue | ForEach-Object {
    $p = Join-Path $_.FullName '.lake\build\lib\lean'
    if (Test-Path $p) { $pkgs += $p }
}
$env:LEAN_PATH = (@('c:\proj\.lake\build\lib\lean', 'c:\proj\mathlib4-master\.lake\build\lib\lean', $outDir) + $pkgs) -join ';'

# enumerate modules under the sub dir; module name is relative to $Root
$files = Get-ChildItem $subDir -Recurse -Filter *.lean | Where-Object { $_.FullName -notmatch '\\.lake\\' }
$moduleToFile = @{}
foreach ($f in $files) {
    $rel = $f.FullName.Substring($Root.Length + 1) -replace '\\', '/' -replace '\.lean$', ''
    $moduleToFile[$rel] = $f.FullName
}

$skipPrefix = @()
if (-not $IncludeProbes) { $skipPrefix += '_probe_' }
$targets = @()
foreach ($k in $moduleToFile.Keys) {
    $base = Split-Path $k -Leaf
    $skip = $false
    foreach ($s in $skipPrefix) { if ($base.StartsWith($s)) { $skip = $true } }
    if (-not $skip) { $targets += $k }
}
$targets = $targets | Sort-Object

function Get-Imports([string]$file) {
    $imps = @()
    foreach ($line in Get-Content -LiteralPath $file -Encoding UTF8) {
        $t = $line.TrimStart()
        if ($t -match '^import\s+([A-Za-z0-9_\.]+)') { $imps += $Matches[1] }
    }
    return $imps
}

$compiled = @{}
$state = @{}   # 0 visiting, 1 done
$failed = @()
$cycle = $null

function Invoke-Compile([string]$mod) {
    if ($state[$mod] -eq 1) { return }
    if ($state[$mod] -eq 0) { throw "import cycle at $mod" }
    $state[$mod] = 0
    $file = $moduleToFile[$mod]
    foreach ($imp in (Get-Imports $file)) {
        if ($moduleToFile.ContainsKey($imp)) { Invoke-Compile $imp }
    }
    $outOlean = Join-Path $outDir (($mod -replace '/', '\') + '.olean')
    $outFolder = Split-Path $outOlean
    New-Item -ItemType Directory -Force -Path $outFolder | Out-Null
    $line = "==== $mod  ($file)"
    Write-Output $line
    Add-Content -LiteralPath $logFile -Value $line -Encoding UTF8
    & $LeanExe -o $outOlean $file 2>&1 | ForEach-Object { Write-Output $_; Add-Content -LiteralPath $logFile -Value $_ -Encoding UTF8 }
    $code = $LASTEXITCODE
    if ($code -ne 0) { $script:failed += $mod }
    $compiled[$mod] = $code
    $state[$mod] = 1
}

New-Item -ItemType Directory -Force -Path $outDir | Out-Null
Set-Content -LiteralPath $logFile -Value "build_bsd start: $(Get-Date -Format o)" -Encoding UTF8
Set-Location -LiteralPath $Root

foreach ($t in $targets) {
    try { Invoke-Compile $t } catch { $script:cycle = $_.Exception.Message; break }
}

Write-Output ""
Write-Output "=== SUMMARY ==="
Write-Output "total modules: $($targets.Count)"
Write-Output "compiled: $($compiled.Count)"
Write-Output "failed: $($failed.Count)"
if ($failed.Count -gt 0) { $failed | ForEach-Object { Write-Output "  FAIL $_" } }
if ($cycle) { Write-Output "CYCLE: $cycle" }
Add-Content -LiteralPath $logFile -Value "build_bsd end: $(Get-Date -Format o), failed=$($failed.Count)" -Encoding UTF8
