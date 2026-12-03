"""Repeat the four complete groups using the original phase84 role filters."""
from small import *
def classic(t):
    st=geo.cpu();build(t);fieldmake(t)
    h=J/'phase84/nine'
    src=(h/'accelerate.py').read_text().split('def enhance(t):')[1].split('if __name__')[0]
    e=dict(HERE=h,J=J,P=P,sp=sp,t=t);exec('if True:\n'+src,e)
    (t/'mark').rename(t/'switch')
    data=json.loads((P/'small.json').read_bytes())['checked'];out={}
    for a in (30,28,26,24):
        src=sp.check_output([t/'u','10',str(30-(52-a)//2)],stderr=sp.DEVNULL)
        p=sp.run([t/'g','5',str(a),'0'],input=src,capture_output=True,check=True)
        trace=list(map(int,p.stderr.split()))
        assert [len(src.splitlines()),digest(src),trace,digest(p.stdout)]==data[str(a)][:4]
        q,z,c=process(t,p.stdout)
        out[str(a)]=[q,z]
        print(a,q[:3],len(z),geo.cpu()-st,flush=True)
    f=P/'classic.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=out,cpu=geo.cpu()-st),indent=1))
    else:assert out==json.loads(f.read_text())['checked']
if __name__=='__main__':
    if not __debug__:raise ValueError
    with tempfile.TemporaryDirectory()as tmp:classic(Path(tmp))
