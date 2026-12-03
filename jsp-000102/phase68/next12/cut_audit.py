"""Check all three cut types against the original labelled 38 records."""
from pathlib import Path
import argparse, gzip, json, resource, subprocess, tempfile, time, hashlib
D=Path(__file__).resolve().parent
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');a=ap.parse_args()
    t=time.monotonic();c=cpu();prices=(D.parents[1]/'phase63/transfer/caps.txt').read_bytes()
    with tempfile.TemporaryDirectory() as f:
        exe=Path(f)/'cuts'
        subprocess.run(['g++','-O3','-std=c++20','-mbmi2',D/'cuts_independent.cpp','-o',exe],check=True)
        r=subprocess.run([exe],input=prices,capture_output=True,check=True)
    first=sorted([int(H),*d] for _,H,*d in json.loads(gzip.decompress((D/'full.json.gz').read_bytes()))['checked']['rows'])
    independent=sorted(list(map(int,s.split())) for s in r.stdout.splitlines())
    assert first==independent and len(independent)==38
    halves=[list(map(int,s.split())) for s in r.stderr.splitlines()]
    assert halves==[[4,120,1,29380],[5,7680,7,800],[6,7920,11,7920]]
    checked=dict(halves=halves,rows_sha256=hashlib.sha256(str(independent).encode()).hexdigest(),rows=len(independent))
    usage=dict(cpu_seconds=round(cpu()-c,3),wall_seconds=round(time.monotonic()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if a.record:(D/'cut-audit.json').write_text(json.dumps(dict(checked=checked,usage=usage),indent=1)+'\n')
    else:assert json.loads((D/'cut-audit.json').read_bytes())['checked']==checked
    print(checked,usage)
if __name__=='__main__':main()

