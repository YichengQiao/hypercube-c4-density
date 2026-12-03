"""Check the attaining graph against the same Lean predicate as the upper bound."""
from core import *
def main(a):
    lean=a.lean.resolve();win=lean.suffix=='.exe'
    assert 'version 4.19.0' in subprocess.check_output([lean,'--version'],text=True)
    root=path('-u',subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip())if win else None
    files=[BRIDGE/'Check68.lean',J/'phase63/localproof/LocalCaps63.lean',BRIDGE/'Bridge68.lean',
           D/'Winner71.lean', D/'q7-299.edges']
    hashes={f.name:sha(f.read_bytes()) for f in files}
    start=cpu();wall=time.monotonic()
    with tempfile.TemporaryDirectory(dir=root)as wd:
        wd=Path(wd)
        for f in files:shutil.copyfile(f,wd/f.name)
        args=(['python.exe',path('-w',BRIDGE/'compile.py'),path('-w',lean),path('-w',wd)]if win else [sys.executable,'-B',BRIDGE/'compile.py',lean,wd])
        usage=json.loads(subprocess.check_output(args+[f.stem for f in files if f.suffix=='.lean'],text=True))
    receipt=D/'winner.json'
    code=usage['Winner71']['output']
    info=dict(checked=hashes,usage=usage,cpu_s=round(cpu()-start+(sum(r['cpu_s']for r in usage.values())if win else 0),3),
              wall_s=round(time.monotonic()-wall,3),peak_lean_kib=max(r['peak_KiB']for r in usage.values()))
    if a.record:receipt.write_text(json.dumps(info,indent=2)+'\n')
    else:assert hashes==json.loads(receipt.read_text())['checked']
    print(info['cpu_s'],info['wall_s'],info['peak_lean_kib'],code)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',action='store_true')
    p.add_argument('--lean',required=True,type=Path)
    main(p.parse_args())
