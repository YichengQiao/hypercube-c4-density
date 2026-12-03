"""Read-only replay. 'geometry' skips archived DRAT, 'drat' uses stored geometry."""
import argparse,subprocess,sys,resource,time
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('route',nargs='?',choices=('all','geometry','drat'),default='all')
args=p.parse_args()
here=Path(__file__).resolve().parent
wall=time.monotonic()
def call(s):
    subprocess.run([sys.executable,'-B',*s.split()],check=True,cwd=here)
if args.route!='drat':
    call('scan71.py')
    call('orbits71.py')
if args.route!='geometry':
    call('models.py 39')
    call('models.py 41')
    call('block.py 0 20')
if args.route!='drat':
    call('glue.py 39')
    call('glue.py 41')
    call('geometry40.py')
if args.route!='geometry':call('proof40.py')
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print(args.route,'child CPU',r.ru_utime+r.ru_stime,'peak child KiB',r.ru_maxrss,'wall',time.monotonic()-wall)

