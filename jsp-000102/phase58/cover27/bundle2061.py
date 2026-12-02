"""Package the additional parity-only refutation independently of the unstrengthened 27 formulas."""
from pathlib import Path
import argparse,json,subprocess,sys,tempfile
from zipfile import ZipFile
from run import HERE,physical,encode,put,sha

def files():
    old=json.loads((HERE/'manifest.json').read_bytes())
    base=next(r.copy() for r in old['cases'] if r['row']==2061)
    base.update(physical_code_sha256=old['source_hashes']['source/physical.py'],checker_sha256=old['source_hashes']['source/drat-trim.c'])
    src=physical.PROJECT/'proof/q6_recheck'; ledger=HERE.parents[1]/'phase56/ledger/remaining.txt.gz'
    return {'verify.py':(HERE/'verify2061.py').read_bytes(),'base-row.json':encode(base),
            'last2061.json':(HERE/'last2061.json').read_bytes(),'2061.drat.gz':(HERE/'2061-radius0.drat.gz').read_bytes(),
            'source/physical.py':Path(physical.__file__).read_bytes(),'source/remaining.txt.gz':ledger.read_bytes(),
            'source/drat-trim.c':(src/'drat-trim.c').read_bytes(),'source/DRAT-LICENSE':(src/'LICENSE').read_bytes(),
            'METHOD.md':(HERE/'SCOPE27.md').read_bytes(),
            'HOW-TO.txt':b'Unpack and run python3 -B verify.py on Linux with Python 3.10+ and GCC. This single-row supplement keeps the 73 charged vertices and adds 277 necessary odd-square constraints to the earlier locally satisfiable chart.\n'}

def main():
    p=argparse.ArgumentParser();p.add_argument('--package',action='store_true');p.add_argument('--receipt',type=Path)
    a=p.parse_args();archive=HERE/'last2061.zip';data=files()
    if a.package:
        with ZipFile(archive,'w') as z:
            for n,d in data.items():put(z,n,d)
    with ZipFile(archive) as z,tempfile.TemporaryDirectory(prefix='last2061-netless-') as tmp:
        assert set(z.namelist())==set(data) and len(z.namelist())==len(data)
        assert all(z.read(n)==v for n,v in data.items())
        z.extractall(tmp);info=json.loads(subprocess.check_output([sys.executable,'-B','verify.py'],cwd=tmp))
    info.update(archive_bytes=archive.stat().st_size,archive_sha256=sha(archive.read_bytes()))
    if a.receipt:a.receipt.write_bytes(encode(info))
    print(info)
if __name__=='__main__':main()
