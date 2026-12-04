from pathlib import Path
import sys
s=(Path(__file__).resolve().parents[1]/'unit/unit.py').read_text().split('if __name__')[0]
exec(s.replace('assert not any(r[-1]for p in q for r in p[-1])','print(name,"open",sum(len(r[-1])for p in q for r in p[-1]),setup.cpu()-st,flush=True)'))
if not __debug__:raise RuntimeError()
solve(Path(sys.argv[1]),Path(sys.argv[2]))
