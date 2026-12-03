"""Pure-kernel clean build. Use --lean /absolute/path/to/lean for Lean 4.19.0."""
import importlib.util,sys,json,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('earlier',P.parents[1]/'phase57/replay.py')
m=importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
m.SOURCES=(P,)+m.SOURCES
m.MODULES=('Chart491',)

def verified():
    # Entries local to this folder use "./", so release placement may vary.
    rows=json.loads((P/'lock.json').read_bytes())
    plan=m.plan(m.MODULES)
    assert set(plan)==set(rows)
    for n,path in plan.items():
        row=rows[n]
        name=path.relative_to(P.parents[1]).as_posix()
        assert row['sha256']==m.sha(path) and row['source']==(
            './'+path.name if path.parent==P else name)
        row['source']=name
    return rows
if __name__=='__main__':
    if not __debug__:raise RuntimeError('no -O')
    rows=verified()
    if sys.argv[1:]==['--check-lock']:
        print(len(rows),'locked Lean sources')
    else:
        if any(k.startswith(('--with-chart','--lock','--write-lock')) for k in sys.argv[1:]):
            raise ValueError('use the supplied lock and chart')
        with tempfile.TemporaryDirectory() as td:
            lock=Path(td)/'lock.json'
            lock.write_text(json.dumps(rows))
            sys.argv.extend(('--lock',str(lock)))
            m.run()

