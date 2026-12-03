from roots import *
import struct,os
def run(o):
    t=cpu();wall=time.monotonic()
    f0=charts(132)
    data=gzip.decompress(o.atlas.read_bytes())
    n=len(data)//32
    qs=list(near())
    ids=range(o.start,o.stop)
    fields="id spectra viable test132 test130 retest132 pairs fit85 fit36 nodes unknown".split()
    with tempfile.TemporaryDirectory()as tmp,tempfile.TemporaryFile()as txt:
        def line(vals):
            txt.write((' '.join(map(str,vals))+'\n').encode())
        line([len(f0)])
        for v in f0:line(v)
        line([n])
        for words in struct.iter_unpack('<8I',data):
            line(words[:6])
        for i in ids:
            h,_,s=qs[i//2]
            line([i,h,*s[i%2],*s[1-i%2]])
        txt.seek(0)
        exe=Path(tmp)/'run'
        opts=[]
        if o.ptx:
            os.environ['FILTER_PTX']=str(o.ptx.resolve())
            opts=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']
        subprocess.run(['g++','-std=c++20','-O3','-march=native',D/(o.code+'.cpp'),*opts,'-o',exe],check=True)
        r=subprocess.run([exe],stdin=txt,stdout=subprocess.PIPE,check=True,text=True)
        rows=[dict(zip(fields,map(int,s.split()),strict=True)) for s in r.stdout.splitlines()]
        assert [v['id']for v in rows]==list(ids)
        body=dict(atlas=hashlib.sha256(data).hexdigest(),rows=rows)
        out=dict(checked=body,cpu_s=round(cpu()-t,3),peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        out['wall_s']=round(time.monotonic()-wall,3)
        out['ptx_sha']=hashlib.sha256(o.ptx.read_bytes()).hexdigest() if o.ptx else None
        print(out['wall_s'],out['ptx_sha'])
        if o.output:
            if o.output.exists():assert json.loads(o.output.read_bytes())['checked']==body
            else:o.output.write_bytes((json.dumps(out,indent=1)+'\n').encode())
        print(len(rows),{k:sum(x[k] for x in rows)for k in fields[1:]},out['cpu_s'],out['peak_child_kib'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('atlas',type=Path)
    p.add_argument('start',type=int)
    p.add_argument('stop',type=int)
    p.add_argument('--code',default='screen')
    p.add_argument('--output',type=Path)
    p.add_argument('--ptx',type=Path)
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    run(p.parse_args())
