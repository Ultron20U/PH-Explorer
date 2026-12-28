@echo off
cd /d "%~dp0"
echo Starting PH-Explorer on http://127.0.0.1:8765 ...

if exist "%~dp0runtime\python\python.exe" (
    "%~dp0runtime\python\python.exe" "%~dp0server.py" --open-browser
    goto :end
)

where python >nul 2>nul
if %ERRORLEVEL% EQU 0 (
    python -c "import sys" >nul 2>nul
    if %ERRORLEVEL% EQU 0 (
        python server.py --open-browser
        goto :end
    )
)
where py >nul 2>nul
if %ERRORLEVEL% EQU 0 (
    py -3 server.py --open-browser
    goto :end
)
echo [ERROR] Python 3 was not found. Download PH-Explorer-Desktop.zip from GitHub Releases (includes portable Python) or install Python 3 from https://www.python.org/downloads/
:end
pause
