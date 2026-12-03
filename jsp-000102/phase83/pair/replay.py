"""Full deterministic native replay in temporary storage or ledger-only check."""
from pathlib import Path
import sys,subprocess as sp,tempfile,json
D=Path(__file__).resolve().parent
def summary():
    read=lambda name:json.loads((D/(name+'.json')).read_bytes())['checked']
    a=read('alone')
    assert a[-1][2:4]==[2,2] and sum(r[1]for r in read('last'))==1723
    for base,offsets in [('zero',[0,24000]),('one',[0]),('many',[0])]:
        total=nodes=roles=0
        for o in offsets:
            assert o==total
            for x,n,r,_,*z in read(base+'-'+str(o)):
                assert x==total and z[-1]==[] and z[-2][-1]==0
                total+=n;roles+=r;nodes+=sum(a[1]for a in z[:-1])
        assert total==read(base)[0][-1]
        print(base,total,roles,nodes)
if __name__=='__main__':
    if not __debug__:raise ValueError
    if '--summary'not in sys.argv:
        with tempfile.TemporaryDirectory()as t:
            for cmd in ['alone','last','zero','density zero 0 24000','density zero 24000 216803',
                     'geo --pilot','positive','tied','audit','density one 0 69457','density many 0 250018']:
                script,*args=cmd.split()
                sp.run([sys.executable,'-B',D/(script+'.py'),t,*args],check=True)
    summary()
