"""Regenerate the four branches, check the terminal streams and replay ten DRATs."""
from pathlib import Path
import sys,hashlib,subprocess as sp,json,resource,tempfile
from collections import Counter
import pairs,twenty,field20,miss,exception
P=Path(__file__).resolve().parent
def cpu():return sum(sum(resource.getrusage(k)[:2])for k in (0,-1))
def make(tmp):
    flags=['g++','-O3','-std=c++20','-march=native','-I',P.parent/'optimal']
    for c in ('search','canon','catalogue'):
        sp.run([*flags,P/(c+'.cpp'),'-o',tmp/c],check=True)
    src=(P.parent/'optimal/field.cpp').read_text().replace('obj.prep(127)','obj.prep(63)')
    sp.run([*flags,'-x','c++','-','-o',tmp/'field'],input=src.encode(),check=True)
    for mod in (twenty,field20,miss,exception):mod.build(tmp/mod.__name__)
def digest(data):return hashlib.sha256(data).hexdigest()
def main(tmp):
    assert __debug__
    tic=cpu();cost={};receipts={}
    def stage(label,exe,data=b'',args=()):
        t=cpu()
        x=sp.run([tmp/exe,*args],input=data,check=True,capture_output=True)
        b=x.stdout
        receipts[label]=dict(rows=b.count(b'\n'),sha256=digest(b),trace=x.stderr.decode().strip().splitlines())
        cost[label]=round(cpu()-t,4)
        print(label,receipts[label]['rows'],cost[label],flush=True)
        return b
    def emit(name,data):
        if '--emit' in sys.argv:
            out=Path(sys.argv[sys.argv.index('--emit')+1])
            out.mkdir(exist_ok=True,parents=True)
            (out/(name+'.txt')).write_bytes(data)
    receipts['bounds']=[pairs.check(),pairs.check(True)]
    make(tmp);cost['setup']=round(cpu()-tic,4)
    five=stage('five','catalogue',args=('rows',))
    base=stage('base','search',five)
    rows=base.splitlines(keepends=True)
    receipts['base']['weights']=dict(Counter(row[:2].decode()for row in rows))
    for label in ['zero','extra']:
        data=b''.join(row for row in rows if (row[:2]==b'67')==(label=='zero'))
        receipts[label]=dict(rows=data.count(b'\n'),sha256=digest(data))
        emit(label,data)
        for k in ([0,8,24]if label=='zero'else [0]):
            data=stage(f'{label}.{k}','field',data,(str(k),))
            if k==8:assert data==(P/'tails.txt').read_text().encode()
        assert not data
    del rows,base
    for name,depths in [('twenty',[0,8,26]),('miss',[0,24,48]),('exception',[0,8])]:
        data=stage(name,name,five)
        data=stage(name+'Canon','canon',data)
        emit(name,data)
        for k in depths:
            data=stage(f'{name}.{k}','field20'if name=='twenty'else 'field',data,(str(k),))
        assert not data
    t=cpu()
    sp.run([sys.executable,'-B',P/'test.py'],check=True)
    cost['drat']=round(cpu()-t,4)
    result=dict(checked=receipts,cost=cost,cpu=cpu()-tic,peak_child_KiB=resource.getrusage(-1).ru_maxrss)
    f=P/'verified.json'
    if '--record'in sys.argv:f.write_text(json.dumps(result,indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==receipts
if __name__=='__main__':
    if not __debug__:raise ValueError()
    with tempfile.TemporaryDirectory()as t:main(Path(t))
