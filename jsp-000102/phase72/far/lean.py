"""Independent sheet-major refutations with checked physical wires and clauses."""
import shutil,argparse
from proof import *
sha=digest
S68=J/'phase68/h11sat'
sys.path[:0]=[str(S68),str(J/'phase61/shore')]
from solve import formula,dimacs
from semantic import labels,final_text
from compact import compact
def compress(rows):return gzip.compress(json.dumps(rows,separators=(',',':')).encode(),mtime=0)
def selection():
    arr=instances()
    if FULL:return [(i,h,list(g)) for i,(h,g) in enumerate(arr)]
    seen=set();selected=[]
    for i,(h,g)in enumerate(arr):
        if g not in seen:seen.add(g);selected.append((i,h,list(g)))
    return selected
def packets(wd,record):
    chosen=selection()
    filename=(D/('full-alt.json.gz' if FULL else 'pilot-alt.json.gz'))
    if record:
        from pysat.solvers import Solver
    else:old=read(filename.name)
    drats=[]
    for f in (S68/'Check68.lean',J/'phase63/localproof/LocalCaps63.lean',S68/'Bridge68.lean'):
        shutil.copyfile(f,wd/f.name)
    modules=['Check68','LocalCaps63','Bridge68']
    includes={};desc=[];groups=[]
    with tempfile.TemporaryDirectory()as td:
        work=Path(td);src=J.parent/'proof/q6_recheck/drat-trim.c'
        if FULL:
            z=src.read_text().replace('#define BIGINIT     1000000','#define BIGINIT     16000')
            src=work/'trim.c';src.write_text(z)
        subprocess.run(['gcc','-O2',src,'-o',work/'c'],capture_output=True,check=True)
        for j,(idx,h,g)in enumerate(chosen):
            n,C=formula(h,g);raw=dimacs(n,C)
            if record:
                with Solver(name='glucose4',bootstrap_with=C,with_proof=True)as sol:
                    sol.conf_budget(1000000)
                    assert sol.solve_limited() is False,j
                    trace='\n'.join(sol.get_proof())+'\n'
            else:trace=old[j][2]
            pair=[idx,sha(raw),trace]
            if not record:assert pair==old[j]
            drats.append(pair)
            (work/'formula').write_bytes(raw);(work/'proof').write_bytes(trace.encode())
            v=subprocess.run([work/'c','formula','proof','-L','trace'],cwd=work,check=True,capture_output=True)
            assert b's VERIFIED'in v.stdout
            files=compact(raw,(work/'trace').read_bytes())
            files['vars.txt'],files['rules.txt']=labels(h,g,n,C)
            if FULL:
                # Each kept rule remains independently checked by Bridge68.
                rules=files['rules.txt'].splitlines(keepends=True)
                ids=[int(r)-1 for r in files['core.ids'].splitlines()]
                files['rules.txt']=b''.join(rules[k] for k in ids)
                files['full.txt']=files['core.txt']
                files['core.ids']=''.join(str(k+1)+'\n'for k in range(len(ids))).encode()
            name=f'far{j}-'
            for k,b in files.items():(wd/(name+k)).write_bytes(b);includes[name+k]=sha(b)
            incl=lambda k:f'(include_str "{name+k}")'
            packet=f'packet {j} {h} {g} '+' '.join(incl(s)for s in ('full.txt','core.txt','core.ids','dense.lrat'))
            desc.append('⟨('+packet+'),(wire '+incl('vars.txt')+' '+incl('rules.txt')+')⟩')
            if len(desc)==30 or j+1==len(chosen):
                group=f'FarBoard{len(groups):02}';groups.append(group)
                code='import Bridge68\nnamespace Holes68.Far72.'+group+'\nopen Holes68 Physical\ndef entries : List Wired := [\n'+',\n'.join(desc)+']\n'+\
                    'theorem validated : entries.all certified = true := by native_decide\nend Holes68.Far72.'+group+'\n'
                (wd/(group+'.lean')).write_text(code)
                desc=[]
                print('prepared',j+1,round(cpu(),2),flush=True)
        assert len(drats)==len(chosen)
    if record:filename.write_bytes(compress(drats))
    else:assert drats==old
    root='import '+'\nimport '.join(groups)+'\nnamespace Holes68.Far72\n'
    root+=final_text(' ++ '.join(k+'.entries'for k in groups),groups,len(chosen))+'end Holes68.Far72\n'
    (wd/'Far72.lean').write_text(root)
    modules+=groups+['Far72']
    for m in modules:includes[m+'.lean']=sha((wd/(m+'.lean')).read_bytes())
    return modules,includes
def run(arg):
    start=cpu();wall=__import__('time').monotonic()
    dst=D/('full-lean.json.gz' if FULL else 'pilot-lean.json.gz')
    if arg.emit:
        fp=Path(arg.emit);fp.mkdir(parents=True,exist_ok=True)
        modules,files=packets(fp,False)
        assert files==read(dst.name)['checked']['files'];print(modules);return
    exe=Path(arg.lean).resolve();win=str(exe).endswith('.exe')
    platform=subprocess.check_output([exe,'--version'],text=True).strip()
    assert '4.19.0,'in platform and '6caaee842e94'in platform
    convert=lambda p:subprocess.check_output(['wslpath','-w',str(p)],text=True).strip()
    folder=None
    if win:
        temp=subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip()
        folder=subprocess.check_output(['wslpath','-u',temp],text=True).strip()
    with tempfile.TemporaryDirectory(dir=folder)as t:
        modules,files=packets(Path(t),arg.record and not ((D/('full-alt.json.gz' if FULL else 'pilot-alt.json.gz'))).exists())
        driver=S68/'compile.py'
        cmd=['python.exe',convert(driver),convert(exe),convert(t)]if win else[sys.executable,'-B',driver,exe,t]
        metrics=json.loads(subprocess.check_output(cmd+modules,text=True))
    secs=cpu()-start+(sum(q['cpu_s']for q in metrics.values())if win else 0)
    checked=dict(indices=[i for i,h,g in selection()],sha=sha(((D/('full-alt.json.gz' if FULL else 'pilot-alt.json.gz'))).read_bytes()),files=files,output=metrics['Far72']['output'])
    if arg.record:dst.write_bytes(compress(dict(checked=checked,cpu_s=round(secs,3),wall_s=round(__import__('time').monotonic()-wall,3),platform=platform,metrics=metrics)))
    else:assert checked==read(dst.name)['checked']
    print(secs,checked['output'])
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--emit');ap.add_argument('--lean')
    opts=ap.parse_args()
    FULL=False
    run(opts)
