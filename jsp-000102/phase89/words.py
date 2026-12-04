"""Replay the four saved physical streams with an independent spin checker."""
from pathlib import Path
import hashlib,gzip,tempfile,subprocess as sp,sys,json,resource
D=Path(__file__).resolve().parent
def sha(raw):return hashlib.sha256(raw).hexdigest()
def main():
    inputs=['10','11','20','21']
    tags=['test89a','test8911','test8920','test8921b']
    with tempfile.TemporaryDirectory()as t:
        check=Path(t)/'verify'
        sp.run(['g++','-O3','-std=c++20','-march=native',D/'verify.cpp','-o',check],check=True)
        rows={}
        for i,name in enumerate(inputs):
            p=D/'words'/(name+'.gz')
            if '--pack'in sys.argv:
                p.parent.mkdir(exist_ok=True)
                p.write_bytes(gzip.compress((Path(sys.argv[sys.argv.index('--pack')+1])/tags[i]).read_bytes(),mtime=0))
            raw=gzip.decompress(p.read_bytes())
            ans=sp.run([check],input=raw,capture_output=True,check=True)
            n,f,b,x=map(int,ans.stderr.split())
            assert n==raw.count(b'\n')and not x and not ans.stdout
            rows[name]=dict(sha256=sha(raw),rows=n,choices=f,splits=b,unresolved=x)
        p=D/'words.json'
        print(rows)
        if '--record'in sys.argv:
            a=resource.getrusage(resource.RUSAGE_CHILDREN)
            p.write_text(json.dumps(dict(rows=rows,cpu_children=a.ru_utime+a.ru_stime,peak_kib=a.ru_maxrss),indent=1)+'\n')
        else:assert rows==json.loads(p.read_bytes())['rows']
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    main()
