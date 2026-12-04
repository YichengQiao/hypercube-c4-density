from pathlib import Path
s=(Path(__file__).resolve().parents[2]/'phase85/arms/run.py').read_text()
exec(s.replace('(15,17):record','(15,):record').replace('defects==57','defects==59').replace('!=114','!=118').replace('0,27,2','0,29,2'))
