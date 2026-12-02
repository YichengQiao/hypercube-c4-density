"""Cold replay of the 88-shape price snapshot. Requires only public phase 63 files."""
from pathlib import Path
import resource,subprocess,sys,time
P=Path(__file__).resolve().parent
def main():
    s=time.monotonic();c=time.process_time()
    for cmd in (('catalogue.py',),('extract.py',),('test.py',),('both.py',),('combine.py',),('combine.py','--proofs')):
        subprocess.run([sys.executable,'-B',str(P/cmd[0]),*cmd[1:]],check=True)
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('cpu',round(time.process_time()-c+u.ru_utime+u.ru_stime,3),'wall',round(time.monotonic()-s,3),'peak_KiB',u.ru_maxrss)
if __name__=='__main__':main()
