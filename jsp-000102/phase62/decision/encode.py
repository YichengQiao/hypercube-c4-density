"""Extend the full A formula with two optional downward closures and full-degree constraints."""
import argparse,gzip,hashlib,json
from pathlib import Path
P=Path(__file__).resolve().parent
BASE=P.parents[1]/'phase61/nonunate-a/type-a-nonunate.cnf.gz'
PARENT='b7db66c75d2ddfea26c6b0ae0c46ffe737e767d74ef21d0ae026477a66c87562'
STAR_MODES=('none','atmost3','three-independent','both')
CLOSURE_MODES=('none','forward','both')

class Gates:
    def __init__(self,top):
        self.top=top
        self.rows=[]
    def fresh(self):
        self.top+=1
        return self.top
    def clause(self,*items):
        s=[];values=set()
        for x in items:
            if x is True or (x is not False and -x in values):return
            if x is not False and x not in values:s.append(x);values.add(x)
        self.rows.append(tuple(s))
    def either(self,inputs):
        z=self.fresh()
        for x in inputs:self.clause(-x,z)
        self.clause(-z,*inputs)
        return z
    def conjunction(self,inputs):
        return -self.either([-x for x in inputs])
    def levels(self,lits,k):
        """The t-th prefix output is equivalent to seeing at least t true inputs."""
        prev=[True]+[False]*k
        for index,x in enumerate(lits):
            out=[True]+[False]*k
            for t in range(1,min(k,index+1)+1):
                a,b=prev[t],prev[t-1]
                v=self.fresh();out[t]=v
                # v iff a or (x and b). Negate Boolean constants separately from signed literals.
                self.clause(not a if isinstance(a,bool) else -a,v)
                self.clause(-x,not b if isinstance(b,bool) else -b,v)
                self.clause(-v,a,x)
                self.clause(-v,a,b)
            prev=out
        return prev

def physical(n):
    es=[(x,x|(1<<i)) for x in range(1<<n) for i in range(n) if not x&(1<<i)]
    return {e:j for j,e in enumerate(es,1)}

def extension(n,top,axis,closure,stars,required=5):
    assert 2<=n<=8 and 0<=axis<n and closure in CLOSURE_MODES and stars in STAR_MODES
    ids=physical(n);gate=Gates(top);d=n-1;m=1<<d
    for offset in ([] if closure=='none' else [0] if closure=='forward' else [0,m-1]):
        down={};excess=[]
        for y in reversed(range(m)):
            v=y^offset
            x=(v&((1<<axis)-1))|((v>>axis)<<(axis+1))
            edge=ids[x,x|(1<<axis)]
            nexts=[down[y|(1<<k)] for k in range(d) if not y&(1<<k)]
            down[y]=gate.either([-edge,*nexts])
            excess.append(gate.conjunction([down[y],edge]))
        gate.clause(gate.levels(excess,required)[required])
    if stars!='none':
        full=[]
        for v in range(1<<n):
            incident=[ids[tuple(sorted((v,v^(1<<i))))] for i in range(n)]
            full.append(gate.conjunction(incident))
        count=gate.levels(full,4)
        if stars in ('atmost3','both'):gate.clause(-count[4])
        if stars in ('three-independent','both'):
            for x,y in ids:gate.clause(-count[3],count[4],-full[x],-full[y])
    return gate.top,gate.rows

def make(closure='both',stars='both'):
    original=gzip.decompress(BASE.read_bytes())
    sha=lambda x:hashlib.sha256(x).hexdigest()
    assert sha(original)==PARENT
    head,body=original.split(b'\n',1);assert head==b'p cnf 3336 22384'
    top,rows=extension(8,3336,0,closure,stars)
    data=b''.join((' '.join(map(str,r))+' 0\n').encode('ascii') for r in rows)
    raw=f'p cnf {top} {22384+len(rows)}\n'.encode()+body+data
    return raw,dict(closure=closure,stars=stars,parent_sha256=PARENT,additional_variables=top-3336,
                    additional_clauses=len(rows),variables=top,clauses=22384+len(rows),bytes=len(raw),
                    sha256=sha(raw),suffix_sha256=sha(data))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--closure',choices=CLOSURE_MODES,default='both');p.add_argument('--stars',choices=STAR_MODES,default='both')
    p.add_argument('--emit',type=Path);p.add_argument('--record',action='store_true')
    a=p.parse_args();raw,facts=make(a.closure,a.stars)
    if a.emit:a.emit.write_bytes(gzip.compress(raw,mtime=0) if a.emit.suffix=='.gz' else raw)
    if a.closure=='both' and a.stars=='both':
        path=P/'model.json';packed=P/'type-a.cnf.gz'
        if a.record:
            packed.write_bytes(gzip.compress(raw,compresslevel=9,mtime=0))
            path.write_text(json.dumps(facts,indent=2)+'\n')
        else:assert gzip.decompress(packed.read_bytes())==raw and json.loads(path.read_bytes())==facts
    print(json.dumps(facts))
