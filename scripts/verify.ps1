$ErrorActionPreference = 'Stop'
foreach ($python in (Get-Command python, python3 -CommandType Application -ErrorAction SilentlyContinue)) {
    & $python.Source -c 'import sys; raise SystemExit(sys.version_info < (3, 10))' *> $null
    if ($LASTEXITCODE -eq 0) {
        & $python.Source (Join-Path $PSScriptRoot 'verify.py') @args
        exit $LASTEXITCODE
    }
}
throw 'Python 3.10 or newer is required.'
