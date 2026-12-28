@echo off
cd /d "%~dp0"
if exist "%~dp0runtime\python\python.exe" (
    "%~dp0runtime\python\python.exe" "%~dp0setup_ai.py"
    goto :end
)
where python >nul 2>nul
if %ERRORLEVEL% EQU 0 (
    python setup_ai.py
    goto :end
)
py -3 setup_ai.py
:end
pause
