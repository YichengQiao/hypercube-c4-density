"""Bounded batch driver. Each shard is sealed before the next one begins."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
from run import GROUPS,HERE

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,choices=(1,2),default=1)
    p.add_argument('--groups',type=int,nargs='*',default=list(range(len(GROUPS))))
    p.add_argument('--lean',required=True)
    p.add_argument('--discover',action='store_true')
    p.add_argument('--work-parent')
    args=p.parse_args()
    jobs=args.groups
    assert len(set(jobs))==len(jobs) and all(0<=j<len(GROUPS) for j in jobs)
    def replay(j):
        a,b=GROUPS[j]; stem=f"part-{a:03d}-{b-1:03d}"
        def run(mode,extra):
            subprocess.run([sys.executable,"-B",str(HERE/'run.py'),mode,str(j),*extra],check=True)
        if args.discover and not (HERE/(stem+".json")).exists():run("discover",[])
        if args.discover and not (HERE/(stem+"-cold.json")).exists():run("check",["--record"])
        if not args.discover:run("check",[])
        if not args.discover or not (HERE/(stem+"-lean.json")).exists():
            extra=["--lean",args.lean]
            if args.discover:extra+=["--record"]
            if args.work_parent:extra+=["--work-parent",args.work_parent]
            run("lean",extra)
        return j
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for j in pool.map(replay,jobs): print("sealed" if args.discover else "verified",j,flush=True)
if __name__=="__main__":main()

