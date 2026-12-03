"""Regenerate the four computations on low prisms, optionally also both wide sweeps."""
import argparse,tempfile,time
from words import *
def run(o):
    start=cpu()
    with tempfile.TemporaryDirectory()as d:
        def call(name,*args):subprocess.run([sys.executable,'-B',D/(name+'.py'),*args],check=True)
        for x in ('words','blind','color','compress'):call(x)
        if o.pilot:call('pilot')
        if o.full:
            call('tree','--work',d)
            call('join','--work',d,'--seconds',str(o.seconds),
                 *(['--ptx',o.ptx.resolve()]if o.ptx else []))
    print('cpu',cpu()-start)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--ptx',type=Path)
    p.add_argument('--full',action='store_true')
    p.add_argument('--pilot',action='store_true')
    p.add_argument('--seconds',type=int,default=3600)
    run(p.parse_args())
