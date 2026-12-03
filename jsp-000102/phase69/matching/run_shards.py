from project import *
import argparse
p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--start',type=int,default=0);p.add_argument('--end',type=int,default=7);a=p.parse_args()
for i in range(a.start,a.end):
    print('shard',i,flush=True)
    subprocess.run([sys.executable,'-B',D/'extend.py','12','--shard',str(i)]+(['--record'] if a.record else []),check=True)

