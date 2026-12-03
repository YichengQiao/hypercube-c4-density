"""Count and optionally stream every maximal 246-edge representation."""
from count import *
import argparse,hashlib
def cases(mode):
    if mode=='small':return entries()
    return [(h,int(w,16))for h,*_,w in json.loads(gzip.decompress((D/(mode+'.json.gz')).read_bytes()))]
def src():
    s=(D/'count.cpp').read_text()
    s=s.replace('struct Run{','std::ofstream save;\nstruct Run{\n'+(D/'fill.hpp').read_text())
    s=s.replace('Run(string word){','Run(string word,W h):holes(h){').replace('visit(1,0,7);','init();visit(1,0,7);')
    s=s.replace('if(!left){count++;return;}','if(!possible(x,y))return; if(!left){count++;line(x);return;}')
    s=s.replace('int main(){','int main(int argc,char**argv){if(argc>1){save.open(argv[1]);assert(save.is_open());}')
    s=s.replace('while(cin>>id>>val){','W holes;while(cin>>id>>holes>>val){').replace('Run t(val);','Run t(val,holes);')
    s=s.replace('cout<<endl;','cout<<"\\n";')
    return s
def run(o):
    start=cpu()
    data=cases(o.kind)
    with tempfile.TemporaryDirectory()as t,tempfile.TemporaryFile()as fp:
        nibble=[str(i&3)+str(i>>2)for i in range(16)]
        for i,(h,w)in enumerate(data[o.start:o.stop],o.start):
            if i%o.skip:continue
            text=''.join(nibble[int(x,16)]for x in format(w,'096x')[::-1])
            fp.write(f'{i} {h} {text}\n'.encode())
        fp.seek(0)
        exe=Path(t)/'all'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',exe],input=src().encode(),check=True)
        r=subprocess.check_output([exe]+([o.export]if o.export else []),stdin=fp)
    rows=[list(map(int,z.split()))for z in r.splitlines()]
    assert [s[0]for s in rows]==[i for i in range(len(data))[o.start:o.stop]if not i%o.skip]
    if o.export:
        with o.export.open('rb')as fp:seal=hashlib.file_digest(fp,'sha256').hexdigest()
    else:seal=None
    v=dict(rows=rows,cpu_s=round(cpu()-start,3),export_sha=seal)
    if o.record:o.record.write_bytes(gzip.compress(json.dumps(v,separators=(',',':')).encode(),mtime=0))
    print(o.kind,len(rows),sum(r[3]for r in rows),sum(bool(r[3])for r in rows),max(r[3]for r in rows),v['cpu_s'],seal)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('kind',choices=['small','exact','dom'])
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int)
    p.add_argument('--skip',type=int,default=1)
    p.add_argument('--record',type=Path)
    p.add_argument('--export',type=Path)
    run(p.parse_args())
