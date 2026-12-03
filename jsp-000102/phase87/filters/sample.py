from pathlib import Path
import sys,gzip,json,hashlib,subprocess as sp
P=Path(__file__).resolve().parent
J=P.parents[1]
sys.path.insert(0,str(J/'phase83/nested'))
import geo
def build(t):
    st=geo.cpu()
    b=(geo.D/'geo.py').read_text().split('def work(t,record):')[1].split('    out={}')[0]
    b=b.replace('55','57').replace('110','114')
    b=b.replace("(D/'extend.cpp').read_text()", "(D/'extend.cpp').read_text().replace('50','52')")
    exec('if True:\n'+b,dict(vars(geo),t=t))
def make(t):
    st=geo.cpu();build(t);out={}
    for a in [26,24,22,20]:
        src=sp.check_output([t/'u','10',str(30-(52-a)//2)],stderr=sp.DEVNULL).splitlines(True)
        # A deterministic stride over seeds rather than over the eventual outputs.
        sub=src[::max(1,len(src)//256)]
        p=sp.run([t/'g','5',str(a),'0'],input=b''.join(sub),capture_output=True,check=True)
        out[a]=[len(src),len(sub),list(map(int,p.stderr.split())),p.stdout.decode()]
        print(a,out[a][:3],geo.cpu()-st,flush=True)
    x=json.dumps(out).encode()
    if '--record'in sys.argv:(P/'sample.gz').write_bytes(gzip.compress(x,mtime=0))
    else:assert x==gzip.decompress((P/'sample.gz').read_bytes())
    print('cpu',geo.cpu()-st)
if __name__=='__main__':
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True);make(t)
