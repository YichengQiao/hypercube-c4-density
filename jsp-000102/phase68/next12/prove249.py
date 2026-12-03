"""Check the physical soundness and full LRAT of all three twelve-hole records in Lean."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,sys,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path[:0]=[str(D.parent/'h11sat'),str(J/'phase61/shore')]
from solve import formula,dimacs,cpu,sha
from semantic import labels
from compact import compact
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True,type=Path);p.add_argument('--record',action='store_true');a=p.parse_args()
    lean=a.lean.resolve();t=cpu();w=time.monotonic();win=lean.suffix=='.exe'
    root=D.parent/'h11sat'
    wpath=lambda p:subprocess.check_output(['wslpath','-w',str(p)],text=True).strip()
    location=None
    if win:
        temp=subprocess.check_output(['python.exe','-c','import tempfile; print(tempfile.gettempdir())'],text=True).strip()
        location=subprocess.check_output(['wslpath','-u',temp],text=True).strip()
    rows=json.loads((D/'closed.json').read_bytes())['checked']['rows']
    assert len(rows)==3 and [r['rows'] for r in rows]==[12,14,12]
    with tempfile.TemporaryDirectory(dir=location) as work,tempfile.TemporaryDirectory() as scratch:
        wd=Path(work);local=Path(scratch)
        for f in ('Check68.lean','Bridge68.lean'):shutil.copyfile(root/f,wd/f)
        shutil.copyfile(J/'phase63/localproof/LocalCaps63.lean',wd/'LocalCaps63.lean')
        checker=local/'checker';subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',checker],check=True,capture_output=True)
        desc=[];hashes=[]
        for j,r in enumerate(rows):
            H=int(r['H'],16);e=r['columns'];assert H.bit_count()==12 and sum(e)==249
            n,clauses=formula(H,e);dat=dimacs(n,clauses);assert sha(dat)==r['formula_sha']
            proof=(D/f'terminal-{j}.drat.gz').read_bytes();assert sha(gzip.decompress(proof))==r['proof_sha']
            (local/'f').write_bytes(dat);(local/'p').write_bytes(gzip.decompress(proof))
            res=subprocess.run([checker,'f','p','-L','trace'],cwd=local,capture_output=True)
            assert res.returncode==0 and b's VERIFIED' in res.stdout
            files=compact(dat,(local/'trace').read_bytes());files['vars.txt'],files['rules.txt']=labels(H,e,n,clauses)
            for name,data in files.items():(wd/f'{j}-{name}').write_bytes(data)
            take=lambda names:' '.join(f'(include_str "{j}-{name}")' for name in names)
            b=f"packet {j} {H} [{','.join(map(str,e))}] "+take(['full.txt','core.txt','core.ids','dense.lrat'])
            wire='wire '+take(['vars.txt','rules.txt']);desc.append(f'⟨({b}),({wire})⟩')
            hashes.append({x:sha(y) for x,y in files.items()})
        src='import Bridge68\nnamespace Holes68.H249\nopen Holes68 Physical\ndef cases : List Wired := [\n'+',\n'.join(desc)+']\n'
        src+='theorem validated : cases.all certified = true := by native_decide\n'
        src+='theorem noPhysicalBoard (p : Wired) (hp : p∈cases) (a b : Nat→Bool) (free : squareFree p.board.holes a b) : ¬goalsMet p.board.goals a b := physicalUnsat p (List.all_eq_true.mp validated p hp) a b free\n#print axioms noPhysicalBoard\nend Holes68.H249\n'
        (wd/'Rows249.lean').write_text(src)
        mods=['Check68','LocalCaps63','Bridge68','Rows249']
        args=(['python.exe',wpath(root/'compile.py'),wpath(lean),wpath(wd)] if win else [sys.executable,'-B',root/'compile.py',lean,wd])+mods
        logs=json.loads(subprocess.check_output(args,text=True))
        checked=dict(tables=hashes,modules={m:sha((wd/(m+'.lean')).read_bytes()) for m in mods},axioms=logs['Rows249']['output'])
    path=D/'bridge249.json';cost=round(cpu()-t+(sum(r['cpu_s'] for r in logs.values()) if win else 0),3)
    if a.record:path.write_text(json.dumps(dict(checked=checked,cpu_s=cost,wall_s=time.monotonic()-w,peak_kib=max(z['peak_KiB'] for z in logs.values())),indent=1)+'\n')
    else:assert json.loads(path.read_bytes())['checked']==checked
    print(checked['axioms'],cost)
if __name__=='__main__':main()
