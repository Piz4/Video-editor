@echo off
cd /d "%~dp0"
python -c "import PIL, imageio_ffmpeg, yt_dlp" 2>nul
if errorlevel 1 (
  echo Installing required packages, please wait...
  python -m pip install -r requirements.txt
)
where pythonw >nul 2>nul
if errorlevel 1 (
  start "" python media_editor.py
) else (
  start "" pythonw media_editor.py
)
exit
