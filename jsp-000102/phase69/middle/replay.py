"""Default merges the published physical keys. --full also rebuilds every geometric and SAT check."""
import argparse, re, subprocess, sys
from scan import D
def run(*args):
    subprocess.run([sys.executable,'-B',*map(str,args)],cwd=D,check=True)
def main():
    p=argparse.ArgumentParser();p.add_argument('--full',action='store_true');args=p.parse_args()
    if args.full:
        for m in (39,40,41):
            run('scan.py',m);run('quota.py',m)
        for path in sorted(D.glob('term-*.json.gz')):
            match=re.fullmatch(r'term-(\d+)-(\d+)(-q)?(-first)?(?:-L(\d+))?\.json\.gz',path.name)
            m,i,q,first,limit=match.groups()
            run('terminal.py',m,i,*(['--quota'] if q else []),*(['--first'] if first else []),*(['--limit',limit] if limit else []))
        run('residual.py')
    run('controls.py')
    run('frontier.py')
if __name__=='__main__':main()
