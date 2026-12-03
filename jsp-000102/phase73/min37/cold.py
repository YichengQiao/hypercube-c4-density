"""Verify in a new directory, with no inherited intermediate or compiled executable."""
from independent import *
import shutil,sys
def main(o):
    start=cpu();wall=time.monotonic();J=D.parents[1]
    names=['phase64/census/atlas131.json.gz','phase64/census/atlas132.json.gz',
           'phase73/near247/spectra.py']
    names+=['phase73/min37/'+s for s in
            'independent.cpp independent.py independent.json extra.hpp min36.py min36.json prisms.json.gz'.split()]
    if o.full:
        names+=['phase73/min37/'+s for s in
                'export.py export.json.gz index.cpp index.py index.json.gz low.py low.json.gz'.split()]
        names+=['phase73/near247/'+s for s in
                '36.json.gz survey.py six.py pair.cpp export.py export.hpp six.json.gz cover.json'.split()]
        names+=['phase71/column/scan.py','phase72/repeat/engine.hpp','../proof/q6_recheck/drat-trim.c',
                'phase73/near248/near37.json.gz']
    if o.sources:
        names+=['phase73/sixwide/'+str(i)+'.json'for i in range(18,21)]+['phase73/six21/merge.json']
    inputs={};jobs=[]
    with tempfile.TemporaryDirectory()as tmp:
        j=Path(tmp)/'jsp-000102';c=j/'phase73/min37';c.mkdir(parents=True)
        for k in names:
            dest=j/k;dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(J/k,dest);inputs[k]=sha(dest.read_bytes())
        def test(*args):
            t=cpu();v=subprocess.run([sys.executable,'-B',*args],cwd=c,text=True,capture_output=True)
            print(v.stdout,v.stderr,flush=True);v.check_returncode()
            jobs.append(dict(command=list(args),cpu_s=cpu()-t,log=v.stdout.strip()))
        if o.full:
            test('low.py');test('export.py','--out','all37')
            test('index.py','all37');test('../near247/export.py','all36')
        if o.sources:
            (c/'external').mkdir()
            for i in range(18,22):
                f=f'u{i}.gz';shutil.copyfile(o.sources/f,c/'external'/f)
        test('independent.py',*(['--sources','external']if o.sources else []),
             *(['--cover','all37']if o.full else []))
        test('min36.py',*(['--cover','all36']if o.full else []))
    out=dict(input_sha=inputs,jobs=jobs,cpu_s=cpu()-start,wall_s=time.monotonic()-wall,
             peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if o.record:
        assert o.full and o.sources
        (D/'cold.json').write_text(json.dumps(out,indent=2)+'\n')
    else:
        lock=json.loads((D/'cold.json').read_bytes())['input_sha']
        assert all(lock[k]==v for k,v in inputs.items())
    print({k:v for k,v in out.items() if k not in ('input_sha','jobs')})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--full',action='store_true')
    p.add_argument('--sources',type=Path)
    p.add_argument('--record',action='store_true')
    main(p.parse_args())
