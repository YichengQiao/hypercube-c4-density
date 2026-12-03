"""Axis-major physical CNFs and Lean LRAT proofs for the 52+247 negative types."""
import argparse, gzip, json, re, shutil, subprocess, sys, tempfile, time, zipfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
J = HERE.parents[1]
BRIDGE = J / 'phase68/h11sat'
sys.path[:0] = [str(BRIDGE), str(J/'phase61/shore')]
from compact import compact
from solve import formula, dimacs, cpu, sha
from semantic import labels, final_text
from near import inputs,read

def cases(balanced=False,old=False):
    if old:
        source=read(HERE/'transports.json.gz')
        used={r[0]for r in source['transports']}
        previous=read(J/'phase69/middle/term-41-0-q-first.json.gz')
        done={int(r['holes'],16)for r in previous['cases']}
        found=set();todo=[]
        for ref,(f,i,h,q,s) in enumerate(source['proofs']):
            if ref not in used or not f.startswith('phase69/'):continue
            assert s is False
            if q==[41]*5+[42]:
                found.add(int(h,16))
            else:todo.append((int(h,16),q))
        assert len(todo)==350 and found==done and len(done)==87
        return todo
    data=inputs(balanced)['charts']
    if balanced:
        answers=read(HERE.parent/'balanced.json.gz')['charts']
        assert all((r['holes'],r['q'])==(s['holes'],s['q'])for r,s in zip(data,answers,strict=True))
        data=[r for r,s in zip(data,answers)if s['sat']is False]
    assert len(data)==(9 if balanced else 254)
    return [(int(r['holes'],16),r['q']) for r in data]

def discover(balanced,archive,old):
    from pysat.solvers import Solver
    start=cpu(); items=[];masks=cases(balanced,old)
    for mask,counts in masks:
        n,c=formula(mask,counts)
        with Solver(name='cadical195',bootstrap_with=c,with_proof=True) as solver:
            solver.conf_budget(45000)
            assert solver.solve_limited() is False,(hex(mask),counts)
            proof=('\n'.join(solver.get_proof())+'\n').encode()
            items.append([sha(dimacs(n,c)),sha(proof),proof.decode()])
    archive.write_bytes(gzip.compress(json.dumps(items,separators=(',',':')).encode(),mtime=0))
    print(len(items),'alternate DRATs; discovery CPU seconds',round(cpu()-start,3),flush=True)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',type=Path)
    ap.add_argument('--discover',action='store_true');ap.add_argument('--record',action='store_true')
    ap.add_argument('--first',action='store_true',help='run only the first physical representative')
    ap.add_argument('--export',type=Path,help='write the complete generated Lean project and its text inputs to a new directory')
    ap.add_argument('--bundle',type=Path,help='pack the expanded verified Lean sources, LRAT inputs and module order')
    ap.add_argument('--balanced',action='store_true')
    ap.add_argument('--old',action='store_true')
    ap.add_argument('--render',action='store_true',help='check archived digests and export Lean inputs without invoking Lean')
    a=ap.parse_args()
    module='Balanced70' if a.balanced else 'Near70'
    prefix='balanced-' if a.balanced else ''
    if a.old:
        if a.balanced:ap.error('choose only one batch set')
        module='Previous70';prefix='old-'
    archive=HERE/(prefix+'drats.json.gz')
    if a.render and (not a.export or a.bundle or a.discover or a.record or a.first):
        ap.error('--render requires --export and an existing full receipt')
    if a.discover:discover(a.balanced,archive,a.old)
    if not a.lean and not a.render:
        if a.discover:return
        ap.error('--lean required except for --discover')
    lean=a.lean.resolve() if a.lean and not a.render else None; win=lean is not None and lean.suffix=='.exe'
    initial=cpu();wall=time.monotonic()
    if lean is not None:
        ver=subprocess.check_output([lean,'--version'],text=True).strip()
        assert 'version 4.19.0' in ver and '6caaee842e94' in ver
    path=lambda exe,arg:subprocess.check_output(['wslpath',exe,str(arg)],text=True).strip()
    place=path('-u',subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip()) if win else None
    masks=cases(a.balanced,a.old);records=json.loads(gzip.decompress(archive.read_bytes()))
    assert len(records)==len(masks)
    if a.first:masks=masks[:1]
    with tempfile.TemporaryDirectory(dir=place) as loc,tempfile.TemporaryDirectory() as scratch:
        w=Path(loc);d=Path(scratch)
        for name in ['Check68','Bridge68']:shutil.copyfile(BRIDGE/(name+'.lean'),w/(name+'.lean'))
        shutil.copyfile(J/'phase63/localproof/LocalCaps63.lean',w/'LocalCaps63.lean')
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',d/'check'],check=True,capture_output=True)
        terms=[]; groups=[]; metrics=[]
        for i,(h,counts) in enumerate(masks):
            n,cs=formula(h,counts);dat=dimacs(n,cs); fh,ph,z=records[i];proof=z.encode()
            assert sha(dat)==fh and sha(proof)==ph
            (d/'f').write_bytes(dat);(d/'p').write_bytes(proof)
            check=subprocess.run([d/'check','f','p','-L','trace'],cwd=d,capture_output=True,check=True)
            assert b's VERIFIED' in check.stdout
            files=compact(dat,(d/'trace').read_bytes())
            files['vars.txt'],files['rules.txt']=labels(h,counts,n,cs)
            for name,data in files.items():(w/f'{prefix}{i}-{name}').write_bytes(data)
            payload=lambda ns:' '.join(f'(include_str "{prefix}{i}-{key}")' for key in ns)
            part=f"packet {i} {h} {counts} "+payload(['full.txt','core.txt','core.ids','dense.lrat'])
            wire='wire '+payload(['vars.txt','rules.txt']);terms.append('⟨('+part+'),('+wire+')⟩')
            metrics.append([i,hex(h),fh,ph,sha(files['dense.lrat'])])
            if len(terms)==10 or i+1==len(masks):
                mod=module+'Batch'+str(len(groups));groups.append(mod)
                src='import Bridge68\nnamespace Holes68.'+mod+'\nopen Holes68 Physical\ndef entries : List Wired := [\n'+',\n'.join(terms)+']\n'
                src+='theorem validated : entries.all certified = true := by native_decide\n'
                src+='theorem length : entries.length = '+str(len(terms))+' := rfl\nend Holes68.'+mod+'\n'
                (w/(mod+'.lean')).write_text(src);terms=[]
        src=''.join(f'import {mod}\n' for mod in groups)+f'namespace Holes68.{module}\n'
        text=final_text(' ++ '.join(m+'.entries' for m in groups),groups,len(masks))
        count='theorem count : cases.length = '+str(len(masks))+' := by simp [cases, '+','.join(g+'.length'for g in groups)+']'
        src+=re.sub('theorem caseIds [^\n]+',count,text)
        src+=f'end Holes68.{module}\n';(w/(module+'.lean')).write_text(src)
        mods=['Check68','LocalCaps63','Bridge68']+groups+[module]
        if a.render:
            stored=json.loads((HERE/(prefix+'all.json')).read_bytes())['checked']
            assert stored['rows']==metrics and stored['sources']=={m:sha((w/(m+'.lean')).read_bytes())for m in mods}
            (w/'modules.txt').write_text('\n'.join(mods)+'\n')
            shutil.copytree(w,a.export)
            print('Rendered',len(masks),'packets; Lean not invoked. CPU',round(cpu()-initial,3))
            return
        args=(['python.exe',path('-w',BRIDGE/'compile.py'),path('-w',lean),path('-w',w)] if win else [sys.executable,'-B',BRIDGE/'compile.py',lean,w])
        logs={}
        print('converted, CPU',round(cpu()-initial,3),flush=True)
        for k in range(0,len(mods),5):
            logs.update(json.loads(subprocess.check_output(args+mods[k:k+5],text=True)))
            print('modules',len(logs),'CPU',round(cpu()-initial+(sum(r['cpu_s'] for r in logs.values()) if win else 0),3),flush=True)
        receipt=dict(rows=metrics,axioms=logs[module]['output'],sources={m:sha((w/(m+'.lean')).read_bytes()) for m in mods})
        if a.bundle:
            with zipfile.ZipFile(a.bundle,'w') as archive:
                pack={f.name:f.read_bytes() for f in w.iterdir() if f.suffix in {'.lean','.lrat','.ids','.txt'}}
                pack['modules.txt']=('\n'.join(mods)+'\n').encode()
                for name,data in sorted(pack.items()):
                    meta=zipfile.ZipInfo(name,(2026,12,3,0,0,0));meta.create_system=3;meta.external_attr=0o644 << 16
                    archive.writestr(meta,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
        if a.export:
            a.export.mkdir(parents=True,exist_ok=False)
            for item in w.iterdir():
                if item.suffix in {'.lean','.lrat','.ids','.txt'}:shutil.copyfile(item,a.export/item.name)
    res=dict(checked=receipt,cpu_s=round(cpu()-initial+(sum(r['cpu_s'] for r in logs.values()) if win else 0),3),
             wall_s=round(time.monotonic()-wall,3),peak_lean_kib=max(r['peak_KiB'] for r in logs.values()))
    dest=HERE/(prefix+('first.json' if a.first else 'all.json'))
    if a.record:dest.write_text(json.dumps(res,indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==receipt
    print(len(masks),'physical refutations',res['cpu_s'],res['peak_lean_kib'],receipt['axioms'],flush=True)
if __name__=='__main__':main()


