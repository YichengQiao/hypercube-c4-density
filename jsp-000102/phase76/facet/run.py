from prepare import *
import resource,time
def cpu():
 r=resource.getrusage(resource.RUSAGE_CHILDREN)
 return r.ru_utime+r.ru_stime+time.process_time()
def run(d,gpu,k,tag,ids=[]):
 start=cpu();wall=time.monotonic()
 data={}
 src=d/f'cases{k}'
 for line in src.open():
    q=tuple(map(int,line.split()[-6:]))
    data.setdefault(q,[]).append(line)
 reports=[]
 for i,(q,lines)in enumerate(sorted(data.items())):
    if ids and i not in ids:continue
    t=cpu();name=tag+'-'+str(i)
    a=d/(name+'.in');b=d/(name+'.out');c=d/(name+'.txt')
    a.write_text(' '.join(str(85-v)for v in q)+'\n'+''.join(lines))
    seeds,qs,vol=bank([q])
    with a.open()as f,b.open('w')as w,c.open('w')as e:
       subprocess.run([gpu/'scan',d/'bank','96',gpu/'f.ptx'],stdin=f,stdout=w,stderr=e,check=True,timeout=225)
    z=c.read_text().splitlines()
    assert z[0]==f'bank {len(qs)} {vol}' and int(z[-1].split()[0])==len(lines)
    cols=[0]*10;left=[]
    for j,row in enumerate(b.open()):
        ix,*v=map(int,row.split())
        assert ix==j and len(v)==10 and v[0]==2*vol and v[6]>=v[7]>=v[8]>=v[9]
        cols=list(map(sum,zip(cols,v)))
        if v[-1]:left.append((ix,v[-1]))
    assert j+1==len(lines)and sum(s.startswith('OPEN ')for s in z)==cols[-1]
    row=dict(id=i,q=list(q),n=len(lines),bank=vol,totals=cols,left=[list(r)for r in left],input=sha(a),output=sha(b))
    reports.append(row);print(i,len(lines),vol,cols[-3:],round(cpu()-t,3),flush=True)
 info=dict(source=sha(src),bank=sha(d/'bank'),rows=reports)
 ans=dict(checked=info,cpu=cpu()-start,wall=time.monotonic()-wall,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 name=P/(tag+'.json')
 if '--record'in sys.argv:name.write_text(json.dumps(ans,indent=1)+'\n')
 assert json.loads(name.read_bytes())['checked']==info
if __name__=='__main__':run(*map(Path,sys.argv[1:3]),int(sys.argv[3]),sys.argv[4],[int(z)for z in sys.argv[5:]if z!='--record'])
