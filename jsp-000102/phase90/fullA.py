"""The exact A profile restricted to at least 59 even squares."""
from pathlib import Path
p=Path(__file__).resolve().parents[1]/'phase89/fullA.py'
s=p.read_text()
assert "('fullA',57,None)" in s
exec(s.replace("('fullA',57,None)","('fullA',59,None)"))
