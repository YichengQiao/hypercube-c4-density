import argparse,collections,gzip,json,subprocess,tempfile,time
from pathlib import Path
from physical import P,cpu
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');a=ap.parse_args();c=cpu();t=time.monotonic()
    charts=json.loads(gzip.decompress((P/'classes.json.gz').read_bytes()))
    words=dict(json.loads(gzip.decompress((P/'odd-words.json.gz').read_bytes()))['checked'])
    def row(i,v):
        h,d,_=charts[i];yield [i,int(h,16),len(v),*d]
        for z in v:yield [int(z,16)>>(64*k)&((1<<64)-1) for k in range(6)]
    raw=''.join(' '.join(map(str,r))+'\n' for i,v in words.items() for r in row(i,v))
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'sh';subprocess.run(['g++','-O3','-std=c++20',P/'shapes.cpp','-o',exe],check=True)
        out=subprocess.check_output([exe],input=raw,text=True)
    stats={};reps=[]
    for r in out.splitlines():
        tag,*vals=r.split();i,*more=map(int,vals)
        if tag=='B':stats[i]=dict(column_frame_group=more[0],representative_orbits=0,words=len(words[i]),spectrum=charts[i][1],H=charts[i][0]);continue
        assert tag=='R';j,n=more;assert stats[i]['column_frame_group']%n==0
        stats[i]['representative_orbits']+=1;reps.append([i,words[i][j],n])
    for i,r in stats.items():
        g=r['column_frame_group'];assert 92160%g==0
        r['labelled_fixed_heavy']=92160//g*r['words'];r['hole_spectrum_frames']=92160//g
    c1=sum(a['labelled_fixed_heavy'] for a in stats.values())
    data=dict(charts=list(stats.values()),orbits=len(reps),with_heavy_axis_fixed=c1,without_fixed_axis=7*c1,representatives=reps)
    f=P/'catalogue.json.gz';use=dict(cpu=round(cpu()-c,3),wall=round(time.monotonic()-t,3))
    if a.record:f.write_bytes(gzip.compress(json.dumps(dict(checked=data,usage=use),separators=(',',':')).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(f.read_bytes()))['checked']==data
    print([(i,r['column_frame_group'],r['representative_orbits'],r['labelled_fixed_heavy']) for i,r in stats.items()],len(reps),c1,7*c1,use)
if __name__=='__main__':main()

