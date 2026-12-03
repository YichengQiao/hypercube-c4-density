"""Check the release, all compiled source digests and the 20 distinct positive orbits."""
import hashlib
import json
from pathlib import Path
import tarfile
from tables import read

D=Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def orbit(h,quota):
    # Independent generator walk. Equal entries of a sorted quota are contiguous.
    shifts=[]
    for j in range(6):
        low=sum(1<<x for x in range(64) if not x>>j&1)
        shifts.append((1<<j,low,0))
        if j<5 and quota[j]==quota[j+1]:
            low=sum(1<<x for x in range(64) if (x>>j)&3==1)
            fixed=sum(1<<x for x in range(64) if (x>>j)&3 in (0,3))
            shifts.append((1<<j,low,fixed))
    seen={h}
    work=[h]
    for x in work:
        for j,low,fixed in shifts:
            y=(x&fixed)|((x&low)<<j)|((x>>j)&low)
            if y not in seen:
                seen.add(y)
                work.append(y)
    return min(seen)


def main():
    manifest=json.loads((D/'release-files.json').read_bytes())
    for name,expected in manifest.items():
        assert digest((D/name).read_bytes())==expected,name
    compiled=json.loads((D/'lean-clean.json').read_bytes())['modules']
    modules={'Sharp70':digest((D/'Sharp70.lean').read_bytes())}
    seen=set()
    with tarfile.open(D/'lean-source.tar.xz','r|xz') as tar:
        for f in tar:
            p=Path(f.name)
            assert f.isfile() and p.name==f.name and p.name not in seen
            seen.add(p.name)
            if p.suffix=='.lean' or p.name in manifest or 'deg/'+p.name in manifest:
                actual=digest(tar.extractfile(f).read())
                if p.suffix=='.lean':
                    modules[p.stem]=actual
                if p.name in manifest:
                    assert actual==manifest[p.name]
                if 'deg/'+p.name in manifest:
                    assert actual==manifest['deg/'+p.name]
    assert len(seen)==4460 and len(modules)==116
    assert modules=={m:r['sha']for m,r in compiled.items()}
    assert all(r['exit_code']==0 and 'sorryAx' not in str(r['axioms']) for r in compiled.values())
    masks=set()
    pointed=set()
    for r in read('balanced.json.gz')['charts']:
        if r['sat']:
            q=tuple(r['q'])
            h=int(r['holes'],16)
            assert q==tuple(sorted(q))
            masks.add(orbit(h,[0]*6))
            pointed.add((q,orbit(h,q)))
    assert masks=={0x71880e0000118,0x118600180061880}
    assert len(pointed)==20 and len({q for q,h in pointed})==11
    print(len(manifest),'verified files,',len(modules),'compiled modules,',len(pointed),'positive orbits')


if __name__=='__main__':
    main()
