"""Independent sheet-major refutations with checked physical wires and clauses."""
import shutil,argparse
from prove import *
S68=J/'phase68/h11sat'
sys.path[:0]=[str(S68),str(J/'phase61/shore')]
from solve import formula,dimacs
from semantic import labels,final_text
from compact import compact
def compress(rows):return gzip.compress(json.dumps(rows,separators=(',',':')).encode(),mtime=0)
def packets(wd,record):
    filename=D/'second.json.gz'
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
        subprocess.run(['gcc','-O2',src,'-o',work/'c'],capture_output=True,check=True)
        for j,(h,g)in enumerate(instances()):
            n,C=formula(h,g);raw=dimacs(n,C)
            if record:
                with Solver(name='glucose4',bootstrap_with=C,with_proof=True)as sol:
                    sol.conf_budget(125000)
                    assert sol.solve_limited() is False,j
                    trace='\n'.join(sol.get_proof())+'\n'
            else:trace=old[j][2]
            pair=[j,sha(raw),trace]
            if not record:assert pair==old[j]
            drats.append(pair)
            (work/'formula').write_bytes(raw);(work/'proof').write_bytes(trace.encode())
            v=subprocess.run([work/'c','formula','proof','-L','trace'],cwd=work,check=True,capture_output=True)
            assert b's VERIFIED'in v.stdout
            files=compact(raw,(work/'trace').read_bytes())
            files['vars.txt'],files['rules.txt']=labels(h,g,n,C)
            name=f'adj{j}-'
            for k,b in files.items():(wd/(name+k)).write_bytes(b);includes[name+k]=sha(b)
            incl=lambda k:f'(include_str "{name+k}")'
            packet=f'packet {j} {h} {g} '+' '.join(incl(s)for s in ('full.txt','core.txt','core.ids','dense.lrat'))
            desc.append('⟨('+packet+'),(wire '+incl('vars.txt')+' '+incl('rules.txt')+')⟩')
            if len(desc)==10 or j==265:
                group=f'AdjBoard{len(groups):02}';groups.append(group)
                code='import Bridge68\nnamespace Holes68.Adj70.'+group+'\nopen Holes68 Physical\ndef entries : List Wired := [\n'+',\n'.join(desc)+']\n'+\
                    'theorem validated : entries.all certified = true := by native_decide\nend Holes68.Adj70.'+group+'\n'
                (wd/(group+'.lean')).write_text(code)
                desc=[]
                print('prepared',j+1,round(cpu(),2),flush=True)
        assert len(drats)==266
    if record:filename.write_bytes(compress(drats))
    else:assert drats==old
    root='import '+'\nimport '.join(groups)+'\nnamespace Holes68.Adj70\n'
    root+=final_text(' ++ '.join(k+'.entries'for k in groups),groups,266)+'end Holes68.Adj70\n'
    (wd/'Adj70.lean').write_text(root)
    modules+=groups+['Adj70']
    for m in modules:includes[m+'.lean']=sha((wd/(m+'.lean')).read_bytes())
    return modules,includes
def run(arg):
    start=cpu();wall=__import__('time').monotonic()
    dst=D/'lean.json.gz'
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
        modules,files=packets(Path(t),arg.record and not (D/'second.json.gz').exists())
        driver=S68/'compile.py'
        cmd=['python.exe',convert(driver),convert(exe),convert(t)]if win else[sys.executable,'-B',driver,exe,t]
        metrics=json.loads(subprocess.check_output(cmd+modules,text=True))
    secs=cpu()-start+(sum(q['cpu_s']for q in metrics.values())if win else 0)
    checked=dict(sha=sha((D/'second.json.gz').read_bytes()),files=files,output=metrics['Adj70']['output'])
    if arg.record:dst.write_bytes(compress(dict(checked=checked,cpu_s=round(secs,3),wall_s=round(__import__('time').monotonic()-wall,3),platform=platform,metrics=metrics)))
    else:assert checked==read(dst.name)['checked']
    print(secs,checked['output'])
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--emit');ap.add_argument('--lean')
    run(ap.parse_args())

