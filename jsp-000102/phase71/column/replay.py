"""Read-only combined 51+249 audit. Choose --lean and/or --drat for negative certificates."""
from core import *

def main(a):
    def run(cmd,*args):
        subprocess.run([sys.executable,'-B',D/cmd,*map(str,args)],check=True)
    # For any four-axis cell with t holes the horizontal cap is <=36+2t.
    values=list(map(int,(J/'phase63/transfer/caps.txt').read_text().split()))
    assert len(values)==4+16+256+65536
    assert max(v-2*h.bit_count()for h,v in enumerate(values[-65536:]))==36
    for cmd,args in [('scan.py',[249]),('quota.py',[249]),('groups.py',[]),('control.py',[])]:
        run(cmd,*args)
    shapes=inputs();ref=refs()
    assert len(shapes)==len(ref)==1055 and sum(len(q)for _,q in shapes)==7379
    check=json.loads((D/'Grouped71_0_1055.json').read_text())['checked']
    assert [x[0]for x in ref]==check['ids']
    for i,h,n,*_ in ref:assert hex(shapes[i][0])==h and len(shapes[i][1])==n
    print('Native geometry, both signed transports, witness and certificate index verified.',flush=True)
    if a.drat:
        for l,r in BANKS:run('batch.py',l,r)
    if a.lean:
        run('core.py',0,1055,'--lean',a.lean)
        run('winner.py','--lean',a.lean)
    if not (a.drat or a.lean):print('No negative certificates rechecked in this mode.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--lean',type=Path);p.add_argument('--drat',action='store_true')
    main(p.parse_args())
