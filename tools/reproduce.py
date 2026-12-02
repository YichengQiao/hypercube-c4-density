"""Reconstruct and replay the stage 55 evidence from a public checkout."""
import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
SEEDBOOK = 'jsp-000102/phase51/anchor-audit/seedbook.gz'
CATALOG = 'jsp-000102/phase45/high/catalog.json'
AUTHOR = 'jsp-000102/phase11/latest/.cache/asymptotic-certificate.zip'
DENSITY = [
    ['phase55/window/window.py','zero'], ['phase55/window/window.py','one'],
    ['phase55/window/window.py','two'], ['phase55/window/catalogue.py'],
    ['phase55/flat/window_audit.py'], ['lean','-j','1','phase55/window/Physical96.lean'],
    ['phase55/flat/flat.py'], ['phase55/flat/alternative.py'], ['phase55/flat/gap.py'],
    ['phase55/flat/mixed.py'], ['phase55/bound/reprice.py'], ['phase55/bound/floor.py'],
    ['phase55/bound/terminal.py'], ['phase55/bound-audit/check.py'],
    ['phase55/labels/replay.py','--four'],
]
FINITE = [['phase55/build/replay.py']]

def require(condition, message):
    if not condition: raise ValueError(message)

def is_finite(path):
    return ('/phase55/build/' in path or path in (SEEDBOOK,'jsp-000102/phase47/geometry/control.edges'))

def read_manifest(suite):
    rows=json.loads((TOOLS/'stage55-files.json').read_bytes())
    require(len(rows)==len({r['path'] for r in rows}),'Duplicate manifest entries')
    for row in rows:
        name=row['path'];p=Path(name)
        require(name.startswith('jsp-000102/') and '..' not in p.parts and '\\' not in name and ':' not in name,
                'Unexpected manifest member: '+name)
        require(row['method'] in ('bundle','upstream','generate'),'Unknown source category')
    if suite=='all':return rows
    return [r for r in rows if is_finite(r['path'])==(suite=='finite')]

def hash_file(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def verified(root,row):
    path=root/row['path']
    if not path.is_file():return False
    if 'raw_sha256' in row:
        with gzip.open(path,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()==row['raw_sha256']
    return path.stat().st_size==row['bytes'] and hash_file(path)==row['sha256']

def install(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent,delete=False) as f:
        f.write(data);tmp=Path(f.name)
    try:os.replace(tmp,path)
    finally:tmp.unlink(missing_ok=True)

def export(source,rows):
    inputs=[r for r in rows if r['method']=='bundle'];count=0
    for row in inputs:
        require(verified(source,row),'Source mismatch: '+row['path'])
        target=ROOT/row['path']
        require(not target.exists() or verified(ROOT,row),'Checkout differs: '+row['path'])
    for row in inputs:
        target=ROOT/row['path']
        if target.is_file():continue
        install(target,(source/row['path']).read_bytes());count+=1
    print(f'{len(inputs)} checked team inputs; {count} files added.',flush=True)

def edge_mask(pairs,n):
    g=bytearray(1<<n);seen=set()
    # Q8 word masks occupy one byte. Q9 data are decoded as endpoint pairs elsewhere.
    require(n==8,'Unexpected dimension')
    for a,b in pairs:
        bit=a^b
        require(0<=a<b<1<<n and bit.bit_count()==1 and (a,b) not in seen,'Invalid edge')
        seen.add((a,b));g[a]|=bit;g[b]|=bit
    require(len(seen)==682,'Seed edge count')
    return bytes(g)

def load_edges(path):
    if path.suffix=='.json':return json.loads(path.read_bytes())['edges']
    return [list(map(int,line.split())) for line in path.read_bytes().splitlines()]

def seedbook(root):
    recipes=json.loads((TOOLS/'seed-recipes.json').read_bytes())
    require(len(recipes)==894,'Seed recipe count')
    ready={};parents={}
    for i,(tag,*params) in enumerate(recipes):
        if tag=='switch':continue
        filename=params[0]
        if filename not in parents:
            pairs=load_edges(root/filename)
            if tag=='file':parents[filename]=edge_mask(pairs,8)
            else:
                require(tag=='facet' and len(pairs)==len({tuple(e) for e in pairs}),'Unknown or repeated Q9 edge')
                require(all(0<=a<b<512 and (a^b).bit_count()==1 for a,b in pairs),'Invalid Q9 edge')
                parents[filename]=pairs
        if tag=='file':ready[i]=parents[filename];continue
        _,axis,origin=params;bit=1<<axis
        require(0<=axis<9 and origin in (0,bit),'Invalid Q9 facet')
        def drop(x):return (x&(bit-1))|((x>>(axis+1))<<axis)
        ready[i]=edge_mask(((drop(a),drop(b)) for a,b in parents[filename] if a&bit==origin and b&bit==origin),8)
    ref=ready[7]
    for i,(tag,*params) in enumerate(recipes):
        if tag!='switch':continue
        bits,extra=params;s=int(bits,16);mask=bytearray(ref)
        for x in range(256):
            for axis in range(8):
                bit=1<<axis;y=x^bit
                if x<y and ((s>>x)^(s>>y))&1:mask[x]^=bit;mask[y]^=bit
        require(len(extra)==len(set(extra)),'Duplicate residual edge')
        for e in extra:
            x,axis=divmod(e,8);bit=1<<axis
            require(0<=x<256 and not x&bit,'Invalid residual edge')
            mask[x]^=bit;mask[x^bit]^=bit
        ready[i]=bytes(mask)
    return b''.join(ready[i] for i in range(len(recipes)))

def derived(root,row):
    if row['path']==SEEDBOOK:
        raw=seedbook(root)
        require(hashlib.sha256(raw).hexdigest()==row['raw_sha256'],'Restored star tables differ')
        return gzip.compress(raw,mtime=0)
    require(row['path']==CATALOG,'Unknown generated input')
    with ZipFile(root/AUTHOR) as z:d=json.loads(z.read('transfer.json'))
    floor=int(d['floor_used'])
    rows=sorted((word,int(s)-floor,str(Fraction(d['penalties'][word]))) for word,s in d['scores'].items() if int(s)>floor)
    debits=json.loads((TOOLS/'recovery-prices.json').read_bytes())
    require(len(rows)==len(debits)==192,'Unexpected author catalogue size')
    raw=(json.dumps([[*r,v] for r,v in zip(rows,debits,strict=True)],indent=1)+'\n').encode()
    require(len(raw)==row['bytes'] and hashlib.sha256(raw).hexdigest()==row['sha256'],'Restored high catalogue differs')
    return raw

def prepare(rows,suite,fetch):
    for r in rows:
        if r['method']=='bundle':require(verified(ROOT,r),'Missing or changed project input: '+r['path'])
    if fetch:
        group={'finite':'seeds','density':'density','all':'all'}[suite]
        subprocess.run([sys.executable,'-B',str(ROOT/'third_party/fetch.py'),'--root',str(ROOT),'--group',group],check=True)
    for r in rows:
        if r['method']=='generate' and not verified(ROOT,r):
            path=ROOT/r['path']
            require(not path.exists(),'Existing generated file differs: '+r['path'])
            install(path,derived(ROOT,r))
        require(verified(ROOT,r),'Missing or changed input: '+r['path'])
    print(f'{len(rows)} required file hashes verified.',flush=True)

def run(suite,lean):
    require(sys.platform.startswith('linux'),'Use Linux or WSL for this mathematical replay')
    require(shutil.which('g++') is not None,'A C++20 compiler named g++ is required')
    if suite!='finite':
        import numpy
        print('NumPy',numpy.__version__,flush=True)
        require('version 4.19.0' in subprocess.check_output([lean,'--version'],text=True),'Lean 4.19.0 is required')
    commands={'finite':FINITE,'density':DENSITY,'all':DENSITY+FINITE}[suite]
    env=os.environ.copy();env.update(PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    require(not env.get('PYTHONOPTIMIZE'),'Python assertion checks must be enabled')
    began=time.monotonic()
    for row in commands:
        cmd=[lean,*row[1:]] if row[0]=='lean' else [sys.executable,'-B',*row]
        print('Running',' '.join(map(str,cmd)),flush=True)
        subprocess.run(cmd,cwd=ROOT/'jsp-000102',env=env,check=True)
    print(f'PASS {len(commands)} replay commands in {time.monotonic()-began:.1f} seconds.',flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('action',choices=('export','prepare','check','replay'))
    ap.add_argument('--source',type=Path,help='original project directory, for maintainer export only')
    ap.add_argument('--suite',choices=('all','finite','density'),default='all')
    ap.add_argument('--fetch',action='store_true',help='fetch pinned external inputs during prepare or replay')
    ap.add_argument('--lean',default='lean',help='Lean 4.19.0 executable')
    a=ap.parse_args();rows=read_manifest(a.suite)
    if a.action=='export':
        if a.source is None or a.fetch:ap.error('export requires --source and accepts no --fetch')
        export(a.source.resolve(),rows);return
    if a.source:ap.error('--source applies only to export')
    if a.action=='check':
        if a.fetch:ap.error('use prepare --fetch to retrieve missing inputs')
        for r in rows:require(verified(ROOT,r),'Missing or changed input: '+r['path'])
        print(f'PASS {len(rows)} manifest entries.');return
    prepare(rows,a.suite,a.fetch)
    if a.action=='replay':run(a.suite,a.lean)
if __name__=='__main__':main()
