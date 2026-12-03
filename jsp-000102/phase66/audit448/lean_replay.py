"""Cold Lean verification. The default checks only theorem files verified in this release."""
import argparse,json,os,shutil,subprocess,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--lean',default='lean')
    parser.add_argument('--totals-only',action='store_true')
    parser.add_argument('--extra',choices=['01','10','13','22'],help='optional higher-cost full raw chart; not claimed in the receipt')
    a=parser.parse_args();exe=shutil.which(a.lean) or str(Path(a.lean).resolve())
    modules=['StarPrice66','FiveTotals66']
    if not a.totals_only:modules.append('Tariff31')
    if a.extra:modules.append('Tariff'+a.extra)
    with tempfile.TemporaryDirectory() as tmp:
        for m in modules:
            shutil.copyfile(D/(m+'.lean'),Path(tmp)/(m+'.lean'));t=time.monotonic()
            opts=['-j','1']+(['-o',m+'.olean'] if m=='StarPrice66' else [])
            p=subprocess.run([exe,*opts,m+'.lean'],cwd=tmp,env={**os.environ,'LEAN_PATH':tmp},capture_output=True)
            log=p.stdout.decode('utf-8')+p.stderr.decode('utf-8')
            print(m,round(time.monotonic()-t,3),'wall seconds',log.strip(),flush=True)
            assert p.returncode==0 and 'sorryAx' not in log and 'ofReduceBool' not in log
if __name__=='__main__':main()
