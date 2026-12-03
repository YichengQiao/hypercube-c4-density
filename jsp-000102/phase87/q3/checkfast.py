from run3 import *
sys.path.insert(0,str(HERE))
import fast
st=prep.cpu()
d=Path(sys.argv[1]);m,b,c,L=load(d);P=pairs(d,m)
old.compile(d,fast.source())
for a in sys.argv[2:]:
 z=json.load(gzip.open(HERE/a));v,h,r=choose(d,m,b,c,L,z['info']['group'],P)
 x=old.measure(d,h,r,z['ids'],z['checked']['limit'],120,a)
 assert z['checked']['source_sha256']==sh(focus.source())
 x['checked']['source_sha256']=sh(focus.source())
 assert z['checked']==x['checked']
print(sh(fast.source()),prep.cpu()-st)
