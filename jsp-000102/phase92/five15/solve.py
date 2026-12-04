from pathlib import Path
s=(Path(__file__).resolve().parents[2]/'phase91/unit/unit.py').read_text()
exec(s.replace("D.parent/'zero'","J/'phase91/zero'").replace("work(t);","").replace('assert not any(r[-1]for p in q for r in p[-1])','print(name,sum(bool(r[-1])for p in q for r in p[-1]),flush=True)'))
