"""Ask for 83 adjoining edges after restoring the two heavy edges."""
from pathlib import Path
import sys
T=Path(__file__).resolve().parent
sys.path[:0]=[str(T.parent/'six2')]
import run2
from run2 import groups,prep,tight,sieve,old,engine,cpu,Counter
import gzip,json,inspect,subprocess,tempfile
def products(k):
 s=inspect.getsource(groups.generate)
 s=s.replace('!=6:','!=2:').replace('assert (far^base).bit_count()==6','if base.bit_count()!=303:continue\n       assert (far^base).bit_count()==2')
 s=s.replace('{7:52,2:65}','{7:32,2:60}').replace('{7:384,2:215}','{7:23712,2:44460}')
 ctx=groups.__dict__.copy()
 exec(s,ctx)
 G=ctx['generate'](k)
 for u,v in G.items():
    assert len(v)==len(set(v))==741
    assert all(x&u==x and (x^u)%(1<<384)==0 for x in v)
 return list(G)
def screen(d,k,start,end):
 F=products(k)[start:end]
 prep.Q[k]={2:(40,42,42,44,51),7:(42,42,42,42,51)}[k]
 prep.words=lambda _:F
 s=inspect.getsource(prep.get)
 i=s.index(' missing=');j=s.index(' m=modes')
 s=s[:i]+' extra=oldextra\n'+s[j:]
 ctx=prep.__dict__.copy()
 ctx['oldextra']=json.load(gzip.open(T.parents[1]/f'phase90/even/high{k}.gz'))['checked']['pre']['extra']
 exec(s,ctx)
 pre=ctx['get'](d,k)
 sj=inspect.getsource(prep.local.build).replace('(D/(name+\'.cpp\')).read_text()','(D/(name+\'.cpp\')).read_text().replace("43-T","45-T")')
 assert '45-T'in sj
 cx=prep.local.__dict__.copy()
 exec(sj,cx)
 ctx=sieve.__dict__.copy()
 ctx['newbuild']=cx['build']
 s=inspect.getsource(sieve.trial).replace('local.build','newbuild').replace('<=43','<=45')
 exec(s,ctx)
 active,z=ctx['trial'](d,k,pre)
 return dict(F=F,pre=pre,active=active.decode(),stats=z)
def inp(d,k,x):
 F=x['F']
 prep.Q[k]={2:(40,42,42,44,51),7:(42,42,42,42,51)}[k]
 prep.words=lambda _:F
 m,b,cs,L=prep.data(d,k,x['pre'])
 pp=[]
 for i,line in enumerate(x['active'].splitlines()):
    u,*v=map(int,line.split());assert u==i
    pp.append({j:m[j][6][2:]for j in v})
 return m,b,cs,L,pp,F
def source():
 s=tight.source()
 assert s.count(b'43')==7 and s.count(b'85')==1
 return s.replace(b'43',b'45').replace(b'-85,',b'-83,')
if __name__=='__main__':
 t=cpu()
 d=Path(sys.argv[1])
 d.mkdir(exist_ok=True)
 if 'pre'in sys.argv:
    x=screen(d,2,0,6)
    (d/'input').write_text(json.dumps(x))
 else:x=json.loads((d/'input').read_text())
 p=inp(d,2,x)
 for i in range(len(x['F'])):
    h,r=engine.prepare_input(p,[i])
    print(i,len(r),Counter((max(p[0][j][5]),45-sum(x[6:10]))for j,x in r.items()))
 if 'build'in sys.argv:old.compile(d,source())
 print(cpu()-t)
