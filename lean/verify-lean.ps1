param([string]$LeanPath = "lean")
$ErrorActionPreference = "Stop"
$lean = (Get-Command $LeanPath -ErrorAction Stop).Source
$work = Join-Path ([IO.Path]::GetTempPath()) ("a403080-square-" + [guid]::NewGuid())
New-Item -ItemType Directory -Path $work | Out-Null
$oldLeanPath = $env:LEAN_PATH
try {
  Copy-Item -Path (Join-Path $PSScriptRoot "*.lean") -Destination $work
  Copy-Item -LiteralPath (Join-Path $PSScriptRoot "build-order.txt") -Destination $work
  Push-Location $work
  try {
    $v = & $lean --version
    $v
    if ($LASTEXITCODE -ne 0 -or $v -notmatch "version 4[.]19[.]0" -or $v -notmatch "6caaee842e94") {
      throw "This proof is pinned to Lean 4.19.0 commit 6caaee842e94."
    }
    $env:LEAN_PATH = "."
    foreach ($module in Get-Content -Encoding UTF8 -LiteralPath "build-order.txt") {
      Write-Output "BUILD $module"
      & $lean "-DwarningAsError=true" -o "$module.olean" "$module.lean"
      if ($LASTEXITCODE -ne 0) { throw "Lean failed while building $module." }
    }
  } finally {
    Pop-Location
    $env:LEAN_PATH = $oldLeanPath
  }
} finally {
  Remove-Item -LiteralPath $work -Recurse -Force
}
