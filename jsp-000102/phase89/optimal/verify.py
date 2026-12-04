from pathlib import Path
import hashlib, subprocess as sp, json, tempfile, sys, resource
from collections import Counter
P=Path(__file__).resolve().parent
def cpu():
    return sum(sum(resource.getrusage(i)[:2])for i in [0,-1])
def go():
    if not __debug__:raise ValueError()
    t0=cpu()
    sp.run([sys.executable,'-B',P/'test.py'],check=True)
    receipts={};timing={'drat':cpu()-t0}
    with tempfile.TemporaryDirectory()as tmp:
        wd=Path(tmp)
        t=cpu()
        for c in ['patterns','seeds','field']:
            sp.run(['g++','-std=c++20','-O3','-march=native',P/(c+'.cpp'),'-o',wd/c],check=True)
        timing['build']=cpu()-t
        for label in ('10','11','20','21'):
            q={};z={};blob=b''
            for c,argv in [('patterns',[*label,'2']),('seeds',[*label,'2']),('field',['0']),('field',['1'])]:
                name=c+(argv[0] if c=='field' else '')
                start=cpu()
                run=sp.run([wd/c,*argv],input=blob,capture_output=True,check=True)
                blob=run.stdout
                q[name]=dict(rows=blob.count(b'\n'),sha256=hashlib.sha256(blob).hexdigest(),
                              trace=[list(map(int,r.split()))for r in run.stderr.splitlines()])
                if name=='seeds':
                    q[name]['weights']=dict(Counter(r.split(b' ',1)[0].decode()for r in blob.splitlines()))
                    if '--emit'in sys.argv:
                        dest=Path(sys.argv[sys.argv.index('--emit')+1])
                        dest.mkdir(exist_ok=True,parents=True)
                        (dest/(label+'.txt')).write_bytes(blob)
                if name=='field0':q[name]['retry']=[list(map(int,r.split()))for r in blob.splitlines()]
                z[name]=round(cpu()-start,4)
            assert not blob
            receipts[label]=q;timing[label]=z
            print(label,q['seeds']['rows'],q['field0']['rows'],q['field1']['rows'],z,flush=True)
    ref=P/'verified.json'
    result=dict(checked=receipts,elapsed_cpu=timing,cpu=cpu()-t0,rss_KiB=resource.getrusage(-1).ru_maxrss)
    if '--record'in sys.argv:ref.write_text(json.dumps(result,indent=1)+'\n')
    else:assert result['checked']==json.loads(ref.read_bytes())['checked']
if __name__=='__main__':go()
