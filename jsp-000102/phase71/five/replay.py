"""Check the four certificate families and their finite reduction."""
from pathlib import Path
import subprocess,sys,argparse,hashlib
D=Path(__file__).resolve().parent
def run():
    p=argparse.ArgumentParser()
    p.add_argument('--stock',action='store_true')
    p.add_argument('--lean',type=Path)
    p.add_argument('--full-lean',action='store_true')
    p.add_argument('--skip-far',action='store_true')
    args=p.parse_args()
    if args.full_lean and not args.lean:p.error('--full-lean requires --lean')
    if not args.skip_far:
        f=D.parents[1]/'phase70/adj/far.py'
        s=f.read_text().replace('([6,5,4] if \'--all\' in args else [6])','[5]')
        assert 'for k in [5]:'in s
        env={'__file__':str(f),'__name__':'oldfar'}
        exec(compile(s,str(f),'exec'),env)
        env['run']([])
    for name in ['positive','project','proof','coupled','across','high40','end40','last','joined']:
        stock=['--stock']if args.stock and name in ['end40','joined']else []
        print(name,flush=True)
        subprocess.run([sys.executable,'-B',D/(name+'.py')]+stock,check=True)
    if args.lean:
        cmd=['--lean',str(args.lean.resolve())]+(['--full']if args.full_lean else [])
        subprocess.run([sys.executable,'-B',D/'lean.py']+cmd,check=True)
if __name__=='__main__':run()
