from prices import *
import tempfile,subprocess as sp,hashlib,inspect
sys.path.insert(0,str(HERE.parent/'other3'))
import joint,both
def make(d):
 st=prep.cpu()
 m,b,c,L=load(d)
 # Use both high-prism projections in a single common coordinate frame.
 joint.bank(d)
 src=HERE.parent/'other3/joint.cpp'
 sp.run(['g++','-O3','-march=native','-std=c++20',src,'-o',d/'probe'],check=True)
 raw=''.join(' '.join(map(str,x[0]+x[1]+x[2]+x[3]+x[6]))+'\n'for x in m)
 (d/'room3').write_text(raw)
 sp.run([d/'probe',d/'six',d/'pairs3'],input=raw.encode(),check=True)
 env=dict(vars(both))
 exec(inspect.getsource(both.probe2).replace('in (3,1):','in (3,):'),env)
 env['probe2'](d)
 print('CPU',prep.cpu()-st)
if __name__=='__main__':
 d=Path(sys.argv[1]);d.mkdir(exist_ok=True)
 make(d)
