"""Independent axis-major physical CNFs and Lean LRAT proofs for the 87 near-shore types."""
import argparse, gzip, json, shutil, subprocess, sys, tempfile, time, zipfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
J = HERE.parents[1]
BRIDGE = J / 'phase68/h11sat'
sys.path[:0] = [str(BRIDGE), str(J/'phase61/shore')]
from compact import compact
from solve import formula, dimacs, cpu, sha
from semantic import labels, final_text

def cases():
    archive = HERE.parent/'middle/term-41-0-q-first.json.gz'
    rows = json.loads(gzip.decompress(archive.read_bytes()))['checked']
    masks = [int(r['holes'],16) for r in rows['cases']]
    assert len(masks)==len(set(masks))==rows['geometric_orbits']==87
    assert all(h.bit_count()==12 for h in masks) and rows['degrees']==[41]*5+[42]
    return masks,rows['degrees']

def discover():
    from pysat.solvers import Solver
    start=cpu(); items=[];masks,counts=cases()
    for mask in masks:
        n,c=formula(mask,counts)
        with Solver(name='cadical195',bootstrap_with=c,with_proof=True) as solver:
            solver.conf_budget(45000)
            assert solver.solve_limited() is False,hex(mask)
            proof=('\n'.join(solver.get_proof())+'\n').encode()
            items.append([sha(dimacs(n,c)),sha(proof),proof.hex()])
    (HERE/'drats.json.gz').write_bytes(gzip.compress(json.dumps(items,separators=(',',':')).encode(),mtime=0))
    print('87 alternate DRATs; discovery CPU seconds',round(cpu()-start,3),flush=True)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',type=Path,required=True)
    ap.add_argument('--discover',action='store_true');ap.add_argument('--record',action='store_true')
    ap.add_argument('--first',action='store_true',help='run only the first physical representative')
    ap.add_argument('--export',type=Path,help='write the complete generated Lean project and its text inputs to a new directory')
    ap.add_argument('--bundle',type=Path,help='pack the expanded verified Lean sources, LRAT inputs and module order')
    a=ap.parse_args(); lean=a.lean.resolve(); win=lean.suffix=='.exe'
    if a.discover:discover()
    initial=cpu();wall=time.monotonic()
    ver=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.19.0' in ver and '6caaee842e94' in ver
    path=lambda exe,arg:subprocess.check_output(['wslpath',exe,str(arg)],text=True).strip()
    place=path('-u',subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip()) if win else None
    masks,counts=cases();records=json.loads(gzip.decompress((HERE/'drats.json.gz').read_bytes()))
    assert len(records)==87
    if a.first:masks=masks[:1]
    with tempfile.TemporaryDirectory(dir=place) as loc,tempfile.TemporaryDirectory() as scratch:
        w=Path(loc);d=Path(scratch)
        for name in ['Check68','Bridge68']:shutil.copyfile(BRIDGE/(name+'.lean'),w/(name+'.lean'))
        shutil.copyfile(J/'phase63/localproof/LocalCaps63.lean',w/'LocalCaps63.lean')
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',d/'check'],check=True,capture_output=True)
        terms=[]; groups=[]; metrics=[]
        for i,h in enumerate(masks):
            n,cs=formula(h,counts);dat=dimacs(n,cs); fh,ph,z=records[i];proof=bytes.fromhex(z)
            assert sha(dat)==fh and sha(proof)==ph
            (d/'f').write_bytes(dat);(d/'p').write_bytes(proof)
            check=subprocess.run([d/'check','f','p','-L','trace'],cwd=d,capture_output=True,check=True)
            assert b's VERIFIED' in check.stdout
            files=compact(dat,(d/'trace').read_bytes())
            files['vars.txt'],files['rules.txt']=labels(h,counts,n,cs)
            for name,data in files.items():(w/f'{i}-{name}').write_bytes(data)
            payload=lambda ns:' '.join(f'(include_str "{i}-{key}")' for key in ns)
            part=f"packet {i} {h} [41,41,41,41,41,42] "+payload(['full.txt','core.txt','core.ids','dense.lrat'])
            wire='wire '+payload(['vars.txt','rules.txt']);terms.append('⟨('+part+'),('+wire+')⟩')
            metrics.append([i,hex(h),fh,ph,sha(files['dense.lrat'])])
            if len(terms)==8 or i+1==len(masks):
                mod='Tight69Batch'+str(len(groups));groups.append(mod)
                src='import Bridge68\nnamespace Holes68.'+mod+'\nopen Holes68 Physical\ndef entries : List Wired := [\n'+',\n'.join(terms)+']\n'
                src+='theorem validated : entries.all certified = true := by native_decide\nend Holes68.'+mod+'\n'
                (w/(mod+'.lean')).write_text(src);terms=[]
        src=''.join(f'import {mod}\n' for mod in groups)+'namespace Holes68.Tight69\n'
        src+=final_text(' ++ '.join(m+'.entries' for m in groups),groups,len(masks))
        src+='end Holes68.Tight69\n';(w/'Tight69.lean').write_text(src)
        mods=['Check68','LocalCaps63','Bridge68']+groups+['Tight69']
        args=(['python.exe',path('-w',BRIDGE/'compile.py'),path('-w',lean),path('-w',w)] if win else [sys.executable,'-B',BRIDGE/'compile.py',lean,w])+mods
        logs=json.loads(subprocess.check_output(args,text=True))
        receipt=dict(rows=metrics,axioms=logs['Tight69']['output'],sources={m:sha((w/(m+'.lean')).read_bytes()) for m in mods})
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
    dest=HERE/('first.json' if a.first else 'all.json')
    if a.record:dest.write_text(json.dumps(res,indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==receipt
    print(len(masks),'physical refutations',res['cpu_s'],res['peak_lean_kib'],receipt['axioms'],flush=True)
if __name__=='__main__':main()
