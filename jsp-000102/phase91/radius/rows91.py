"""Rows for 59 defects and odd distance thresholds."""
from pathlib import Path
OLD=Path(__file__).resolve().parents[2]/'phase85/radius'
exec((OLD/'rows85.py').read_text().replace("57","59").replace("(25,23,21,19)","(27,25,23,21,19)"))
