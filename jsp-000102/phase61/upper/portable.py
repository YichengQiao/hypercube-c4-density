"""Rebuild the two recorded Q4-root checks from the public checkout's finite inputs."""
import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import urllib.request

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
PIN='47fa353234ddb9adeab83dd91abbae16e649a52b'
URL='https://raw.githubusercontent.com/zhelizhou/hypercube-c4/'+PIN+'/q8/'
SOURCES={
    'independent_q4.cpp':('tools/finite8_full_oracle_independent/independent_q4.cpp','df2cc05dd8f96ef7d9497d57ee01106e8cb4eed10dff173749a16f48f2b53211'),
    'oracle_matrices.txt':('certificate/oracle_matrices.txt','1a909bcc59b9ff22c679fc0d2c0ffed6e6a145e83688053793319e746feee372'),
    'oracle_linear.txt':('certificate/oracle_linear.txt','1c2c16f76a493f9b171a145d7748b7993b1e092a5716524f43f9d6ef03c02506'),
}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--oracle-dir',type=Path,help='offline directory holding the three SHA-256-verified upstream files')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='cube61-rooted-') as tmp:
        root=Path(tmp)
        def copy(src,dst):
            path=root/dst
            path.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src,path)
        stage=Path('jsp-000102/phase61/upper')
        for name in ['run.py','audit.py','root.inc','pricing.json','audit.json']:
            copy(HERE/name,stage/name)
        for name in ['profile683.py','q4.json','facets.json','profiles.json','planes.json','star-planes.json']:
            copy(HERE/'prior'/name,Path('jsp-000102/phase9/upper')/name)
        for rel in ['jsp-000102/phase60/tournament/representatives.txt.gz','jsp-000102/phase60/tournament/sieve.json','verification/q8_odd_square_682.json']:
            copy(ROOT/rel,rel)
        for name,(upstream,digest) in SOURCES.items():
            if args.oracle_dir:
                data=(args.oracle_dir/name).read_bytes()
            else:
                with urllib.request.urlopen(URL+upstream,timeout=60) as response:
                    data=response.read()
            if sha256(data).hexdigest()!=digest:
                raise ValueError('upstream SHA-256 mismatch for '+name)
            src=root/'sources/upper683'/name
            src.parent.mkdir(parents=True,exist_ok=True)
            src.write_bytes(data)
            if name.endswith('.txt'):
                copy(src,Path('jsp-000102/phase9/upper/.inputs/q8/certificate')/name)
        for program in ['run.py','audit.py']:
            subprocess.run([sys.executable,'-B',program],cwd=root/stage,check=True)
if __name__=='__main__':
    main()
