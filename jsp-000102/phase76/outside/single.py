"""A folded LP for one fixed column. An upper estimate only."""
from probe import *
import gzip
D=Path(__file__).resolve().parent
C=[[int(x)for x in s.split()]for s in (D.parents[1]/'phase63/transfer/caps.txt').read_text().splitlines()]
Q5=[80,85,90,95,100,101,104,107,108,109,110,111]+[112]*21
def data(k):
    cols=sorted(y for y in univ if y%8!=k and not y//8>>k&1)
    b=[1+int(not(active(y//8,k)and active(y//8^(1<<(y%8)),k)))for y in cols]
    vertices=[x for x in range(256)if not x>>k&1]
    missing={x for x in vertices if not active(x,k)}
    pos={v:i for i,v in enumerate(cols)}
    rows=[]
    for l in range(2,7):
        for js in combinations(sorted(set(range(8))-{k}),l):
            mask=sum(1<<j for j in js)
            offs=sorted(x for x in vertices if not x&~mask)
            for x in vertices:
              if x&mask:continue
              es=[pos[8*(x+y)+j]for y in offs for j in js if not y>>j&1]
              holes=sum(1<<i for i,y in enumerate(offs)if x+y in missing)
              cap=C[l-1][holes]if l<5 else Q5[holes.bit_count()]if l==5 else min(264,304-64+holes.bit_count())
              shortage=sum(b[e]for e in es)-cap
              if shortage>0:rows.append((shortage,es))
    return cols,b,rows
def run():
    t=time.process_time();vals=[]
    for k in range(8):
        cols,b,rows=data(k);s=hp.Highs()
        s.setOptionValue('output_flag',False);s.setOptionValue('threads',1)
        n=len(b);s.addVars(n,[0]*n,b);s.changeColsCost(n,list(range(n)),[1]*n)
        for v,es in rows:s.addRow(v,hp.kHighsInf,len(es),es,[1]*len(es))
        s.run()
        vals.append(q[k]+sum(b)-s.getObjectiveValue())
        print(k,vals[-1],time.process_time()-t,flush=True)
    if '--record'in sys.argv:
        (D/'single.json').write_text(json.dumps(dict(estimated=vals,cpu_s=time.process_time()-t)))
if __name__=='__main__':run()
