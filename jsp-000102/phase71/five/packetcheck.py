"""Prepare all 196 batches in a fresh Linux temp directory, without running Lean."""
from lean import *
def main():
    start=cpu()
    with tempfile.TemporaryDirectory()as tmp:
        wd=Path(tmp)
        names,rows=generate(wd,list(range(1568)))
        material=sum(f.stat().st_size for f in wd.iterdir())
        checked=dict(catalog=digest(json.dumps(rows,sort_keys=True).encode()),
            modules=digest(b''.join((wd/(n+'.lean')).read_bytes()for n in names)),
            batches=len(names)-1,bytes=material)
    out=dict(checked=checked,cpu_s=round(cpu()-start,3))
    if '--record'in sys.argv:(D/'packets.json').write_text(json.dumps(out,indent=2)+'\n')
    else:assert checked==json.loads((D/'packets.json').read_text())['checked']
    print(out)
if __name__=='__main__':main()
