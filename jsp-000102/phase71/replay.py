import json, sys, argparse
from pathlib import Path
D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent/'phase69'))
from checks import execute
jobs = [('legacy','../phase66/native.py')] + [
    ('native', *line.split()) for line in [
    'adjacent.py','../phase70/adj/far.py --all','column/replay.py',
    'four/replay.py','four/farcheck.py','five/replay.py --stock',
    'j42/batches.py','j42/match.py','j42/match.py --audit',
    'j42/all_sites.py','j42/equality.py']]
if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--receipt',type=Path)
    p.add_argument('--start',type=int,default=0)
    a=p.parse_args()
    rows=json.loads(a.receipt.read_text())[:a.start] if a.start else []
    assert len(rows)==a.start
    for job in jobs[a.start:]:
        rows.append(execute(job,D,None))
        if a.receipt:
            a.receipt.write_text(json.dumps(rows,indent=1)+'\n')
    from sites.export import generate
    for name, data in zip(('rows.txt','matches.txt'),generate(),strict=True):
        assert (D/'sites'/name).read_bytes()==data
    print('CPU seconds',sum(r['cpu_s'] for r in rows))
