from pathlib import Path
import argparse, subprocess, sys, time, resource
p=argparse.ArgumentParser();p.add_argument('--four',action='store_true');o=p.parse_args()
root=Path(__file__).resolve().parent;t=time.monotonic()
for name in ['seven','independent','finite']+(['four'] if o.four else []):
    subprocess.run([sys.executable,'-B',root/(name+'.py')],check=True,cwd=root)
u=resource.getrusage(resource.RUSAGE_CHILDREN)
print('PASS elapsed %.3f, child CPU %.3f, peak child RSS %d KiB'%(time.monotonic()-t,u.ru_utime+u.ru_stime,u.ru_maxrss))

