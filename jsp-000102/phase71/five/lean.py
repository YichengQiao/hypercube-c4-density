"""Optional Lean 4.19 Std-LRAT verification of batches of full formulas."""
from proof import *
import argparse,shutil,time
from importlib import import_module
sys.path.insert(0,str(J/'phase61/shore'))
from compact import compact
SH=J/'phase68/h11sat'
names=['proofs','across','end40','joined']
size=[501,184,706,177]
def generate(wd,indices,chunk=8):
    jobs=[]
    names_in=['proof','across','end40','joined']
    for group,k in enumerate(names):
        module=import_module(names_in[group])
        assert Path(module.__file__).resolve().parent==D
        records=read(k+'.json.gz'); charts=module.instances()
        assert len(charts)==len(records)==size[group]
        for i,record in enumerate(records):jobs.append((module,record,charts[i],group,i))
    catalog=[];modules=['Check68']
    shutil.copyfile(SH/'Check68.lean',wd/'Check68.lean')
    group=[]
    with tempfile.TemporaryDirectory()as td:
        t=Path(td);src=J.parent/'proof/q6_recheck/drat-trim.c'
        (t/'check.c').write_text(src.read_text().replace('#define BIGINIT     1000000','#define BIGINIT     16000'))
        subprocess.run(['gcc','-O2',t/'check.c','-o',t/'c'],check=True,capture_output=True)
        for j,ix in enumerate(indices):
            m,a,r,n,i=jobs[ix]
            if n==0:
                h,q=r;meta=[h,*q];nv,c=m.encode(h,list(q));assert a['q']==list(q) and a['h']==hex(h)
            else:
                meta=r;nv,c=m.encode(r);assert a['r']==r
            b=('p cnf %d %d\n'%(nv,len(c))+''.join(' '.join(map(str,x))+' 0\n' for x in c)).encode()
            assert digest(b)==a['sha256'] and a['id']==i
            (t/'f').write_bytes(b);(t/'p').write_bytes(a['drat'].encode())
            run=subprocess.run([t/'c','f','p','-L','lrat'],cwd=t,capture_output=True,check=True)
            assert b's VERIFIED' in run.stdout
            out=compact(b,(t/'lrat').read_bytes())
            label=f'b{ix}-'
            for k,v in out.items():(wd/(label+k)).write_bytes(v)
            catalog.append([ix,n,i,digest(b),{k:digest(v) for k,v in out.items()}])
            args=' '.join(f'(include_str "{label}{k}")'for k in ('full.txt','core.txt','core.ids','dense.lrat'))
            group.append(f'packet {ix} {n} {meta} '+args)
            if len(group)==chunk or j+1==len(indices):
                name='Five71Batch'+str(len(modules)); modules.append(name)
                code='import Check68\nnamespace '+name+'\nopen Holes68\ndef boards : List Board := [\n'+',\n'.join(group)+']\n'
                code+='''theorem valid : boards.all checked = true := by native_decide
theorem impossible (p : Board) (h : p ∈ boards) (v : Nat → Bool) : ¬ Sat v p.full :=
  fullUnsat p (List.all_eq_true.mp valid p h) v
#print axioms impossible
'''
                (wd/(name+'.lean')).write_text(code+'end '+name+'\n',encoding='utf-8');group=[]
    return modules,catalog
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',required=True)
    p.add_argument('--full',action='store_true')
    p.add_argument('--record',action='store_true')
    args=p.parse_args(); exe=Path(args.lean).resolve()
    assert sum(size)==1568
    indices=list(range(sum(size)))if args.full else [j for s in range(4)for j in (sum(size[:s]),sum(size[:s+1])-1)]
    win=str(exe).endswith('.exe')
    ver=subprocess.check_output([exe,'--version'],text=True).strip()
    assert '4.19.0,'in ver and '6caaee842e94'in ver
    conv=lambda p:subprocess.check_output(['wslpath','-w',str(p)],text=True).strip()
    folder=None
    if win:
        temp=subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip()
        folder=subprocess.check_output(['wslpath','-u',temp],text=True).strip()
    t=cpu();start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=folder)as tmp:
        wd=Path(tmp)
        names,rows=generate(wd,indices)
        src={m:digest((wd/(m+'.lean')).read_bytes()) for m in names}
        driver=SH/'compile.py'
        cmd=['python.exe',conv(driver),conv(exe),conv(tmp)]if win else[sys.executable,'-B',driver,exe,tmp]
        summary=json.loads(subprocess.check_output(cmd+names,text=True))
    total=cpu()-t+int(win)*sum(s['cpu_s'] for s in summary.values())
    ck=dict(rows=rows,sources=src)
    cost=dict(cpu_s=round(total,3),wall_s=round(time.monotonic()-start,3),maxLeanKiB=max(t['peak_KiB']for t in summary.values()))
    file=D/('lean-full.json.gz'if args.full else'lean-sample.json.gz')
    if args.record:file.write_bytes(gzip.compress(json.dumps(dict(checked=ck,metrics=summary,version=ver,**cost),separators=(',',':')).encode(),mtime=0))
    elif file.exists():assert ck==read(file.name)['checked']
    print(len(rows),cost,summary[names[-1]]['output'])
if __name__=='__main__':main()
