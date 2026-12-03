from pathlib import Path
p=Path(__file__).resolve().parents[1]/'v7/replay.py'
s=p.read_text()
s=s.replace("{'large':[31855],'single':[128000,128000,128000,129138]}","{'all':[129613]}")
s=s.replace("['36','35','25','26','15','17','16']","['36','35','34','24','25','26']")
s=s.replace("load(f'independent-{q}')['checked'][1][0]","load('independent')['checked'][1][0][0]")
s=s.replace("    invoke('sample')","").replace("    invoke('lookup')","")
exec(s)
