"""Audit the independent three-point shore using a labelled 21-edge model and direct physical CNFs."""
import argparse
import ast
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
from functools import reduce
import gzip
import hashlib
import io
import json
import operator
import resource
import subprocess
import tempfile
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
STAGE = HERE.parent
J = STAGE.parent


def sha(b):
    return hashlib.sha256(b).hexdigest()


def decision_source(name):
    folder=STAGE/"decision"
    archive=folder/"certificates.zip"
    if archive.is_file():
        src=archive
    else:
        data=b"".join((folder/f"certificate-part-{i}.bin").read_bytes() for i in (1,2))
        expected=json.loads((folder/"discovery.json").read_text())
        assert sha(data)==expected["archive_sha256"]
        src=io.BytesIO(data)
    with ZipFile(src) as z:
        return z.read("source/"+name)


def physical_code():
    alternatives = [J/"phase57/spins/physical.py", STAGE/"decision/source/physical.py"]
    path = next((p for p in alternatives if p.is_file()), None)
    if path is not None:
        return path.read_bytes()
    return decision_source("physical.py")


def c_checker():
    options = [J.parent/"proof/q6_recheck/drat-trim.c", STAGE/"decision/source/drat-trim.c"]
    for p in options:
        if p.is_file():
            return p.read_bytes()
    return decision_source("drat-trim.c")


def direct_checker():
    # Load only the geometric predicates. Importing encoder.py here would
    # read the unrelated adjacent-shore word list and reset physical.readrow.
    source = (STAGE/"decision/verify.py").read_bytes()
    keep = {"edge", "ep", "geometry", "clauses"}
    tree = ast.parse(source)
    tree.body = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in keep]
    assert len(tree.body) == len(keep)
    namespace = {"combinations": combinations, "defaultdict": defaultdict}
    exec(compile(tree, str(STAGE/"decision/verify.py"), "exec"), namespace)
    return namespace


def xor(values):
    return reduce(operator.xor, values, 0)


def structural():
    # In an independent shore each physical face can touch at most two
    # centers. If both touch they are opposite corners of this unique square.
    dist_types={tuple(sorted((a.bit_count(),b.bit_count(),(a^b).bit_count())))
                for a,b in combinations(range(1,128),2)
                if min(a.bit_count(),b.bit_count(),(a^b).bit_count())>=2}
    local=[(a,b) for a in range(3) for b in range(3)]
    for a,b in local:
        assert (a+b)//2 <= a*(a-1)//2+b*(b-1)//2+int(bool(a%2 and b%2))
    profiles=[(a,b,c) for a in range(4) for b in range(a,4) for c in range(b,4) if a+b+c==8]
    assert profiles==[(2,3,3)] and (6*8-28)//2==10
    centered=sum(s*(s-1)//2 for s in profiles[0])
    necessary={ds for ds in dist_types if centered+ds.count(2)>=10}
    assert necessary=={(2,2,2)} and len(dist_types)==17
    return {"independent_distance_types":len(dist_types),"star_sizes":[2,3,3],
            "required_cancellations":10,"within_center_pair_budget":centered,"possible_distances":[2,2,2]}


def orbit_cover(words, faces, stars, edge, ep):
    shore = (0,3,5)
    cube_edges = sorted({edge(v, v^(1<<i)) for v in shore for i in range(7)})
    assert len(cube_edges) == 21
    colors = [next(j for j,v in enumerate(shore) if v in ep(e)) for e in cube_edges]
    color_masks = [sum(1<<p for p,c in enumerate(colors) if c==j) for j in range(3)]
    num = {f:j for j,f in enumerate(faces)}
    facebits = {e:sum(1<<num[f] for f in stars[e]) for e in stars}
    horizontal = {e:sum(1<<num[f] for f in stars[e] if not faces[f][1]&128) for e in cube_edges}
    def mask(ns): return sum(1<<i for i in ns)
    # Exhaust four lower switches by their physical syndrome, then join upper complements.
    lowers = {}
    for ix in combinations(range(21),4):
        es = [cube_edges[i] for i in ix]
        if xor(horizontal[e] for e in es).bit_count() == 16:
            lowers[mask(ix)] = es,xor(1<<(e%8) for e in es)
    upper_332 = upper_count = joins = 0
    candidates = set()
    for indices in combinations(range(21),8):
        m = mask(indices)
        if sorted((m&c).bit_count() for c in color_masks) != [2,3,3]:
            continue
        upper_332 += 1
        hi = [cube_edges[i] for i in indices]
        if xor(horizontal[e] for e in hi).bit_count() != 28:
            continue
        upper_count += 1
        parity_hi = xor(1<<(e%8) for e in hi) ^ 128
        for ix in combinations([i for i in range(21) if not m>>i&1],4):
            lower = lowers.get(mask(ix))
            if lower is None:
                continue
            joins += 1
            lo,parity_lo = lower
            if (parity_lo^parity_hi).bit_count() in (1,7):
                candidates.add(tuple(sorted(lo+[1024+e for e in hi]+[8*v+7 for v in shore])))
    # A triple (0,3,5) uses the first three columns; it is stabilized by each
    # permutation of those columns followed by a uniquely determined translation.
    generators = []
    for head,tail in product(permutations(range(3)), permutations(range(3,7))):
        axis = head+tail+(7,)
        def perm(x):return sum(((x>>i)&1)<<a for i,a in enumerate(axis))
        for move in shore:
            if {perm(v)^move for v in shore} != set(shore):
                continue
            generators.append({e:edge(perm(ep(e)[0])^move, perm(ep(e)[1])^move)
                               for e in {f for w in words for f in w}})
    assert len(generators)==144
    index={w:i for i,w in enumerate(words)}
    assert len(index)==67
    all_images = {tuple(sorted(g[e] for e in w)) for g in generators for w in words}
    assert all_images==candidates
    # The labelled cover above never uses a canonical key. Independently inspect
    # the physical square images used by the shared quotient on the 67 words.
    key_source=(J/"phase57/canonical_key.py").read_bytes()
    key_env={}
    exec(compile(key_source,"canonical_key.py","exec"),key_env)
    def canon(w):
        sig,(root,ax)=key_env["key"]([ep(e) for e in w])
        def image(x):return sum((x>>a&1)<<i for i,a in enumerate(ax))
        assert sorted(ax)==list(range(8)) and 0<=root<256
        fs=xor(facebits[e] for e in w)
        coord=sorted((image((x^root)&~p)<<8)|image(p) for f,(x,p) in faces.items() if fs>>num[f]&1)
        assert len(coord)==53 and tuple(coord)==sig
        return tuple(coord)
    sigs={canon(w) for w in words}
    assert len(sigs)==67
    assert (upper_332,upper_count,joins,len(candidates))==(77175,1500,36816,6912)
    return {"three_star_upper_assignments":upper_332,"upper_28":upper_count,"upper_lower_28_16":joins,
            "profile_A_labelled":len(candidates),"different_input_words":len(words),"different_canonical_images":len(sigs),
            "explicit_stabilizer_elements":len(generators),"covered_by_stabilizer":len(all_images),
            "further_full_cube_witnesses":len(candidates-all_images)}


def run():
    then=time.monotonic()
    direct=direct_checker()
    faces,stars=direct["geometry"]()
    data=gzip.decompress((HERE/"independent-words.txt.gz").read_bytes())
    words=[tuple(map(int,l.split())) for l in data.splitlines()]
    assert words==sorted(set(words))
    result=orbit_cover(words,faces,stars,direct["edge"],direct["ep"])
    result["distance_argument"]=structural()
    book=json.loads((HERE/"independent-decisions.json").read_bytes())
    parities=Counter()
    checks=[]
    with tempfile.TemporaryDirectory(prefix="cube59-triad-audit-") as tmp:
        out=Path(tmp)
        src=physical_code()
        model_env={"__name__":"_triad_audit_private_physical","__file__":str(out/"package/phase57/spins/physical.py")}
        exec(compile(src,model_env["__file__"],"exec"),model_env)
        model_env["readrow"]=lambda i:list(words[i])
        csrc=c_checker()
        (out/"checker.c").write_bytes(csrc)
        subprocess.run(["gcc","-std=gnu99","-O2","checker.c","-o","checker"],cwd=out,check=True,capture_output=True)
        archive=HERE/"independent-proofs.zip"
        assert sha(archive.read_bytes())==book["archive_sha256"]
        with ZipFile(archive) as z:
            assert len(words)==len(book["rows"])==len(z.namelist())==67
            assert set(z.namelist())=={f"{i}.gz" for i in range(67)}
            for i,(w,rec) in enumerate(zip(words,book["rows"])):
                assert rec["row"]==i and list(w)==rec["word"] and rec["status"]=="UNSAT"
                even=reduce(operator.xor,(stars[e] for e in w),set())
                assert len(set(w))==15 and len(even)==53
                counts=Counter(faces[f][1] for f in even)
                odd_axes=xor(1<<(e%8) for e in w)
                assert odd_axes.bit_count() in (1,7)
                assert all(counts[(1<<a)|(1<<b)]%2==((odd_axes>>a)^(odd_axes>>b))%2
                           for a,b in combinations(range(8),2))
                cross=[sum(1 for f in even if faces[f][1]>>a&1) for a in range(8)]
                side=[sum(1 for f in even if not faces[f][1]&128 and bool(faces[f][0]&128)==s) for s in (False,True)]
                assert (min(cross),cross[7],side)==(9,9,[16,28])
                parities[odd_axes.bit_count()]+=1
                c,geom=model_env["make"](i,None,spins=False,roots_mode="empties")
                represented={abs(l)-1 for cl in c.cl for l in cl if abs(l)<c.one}
                extras=[f for f in model_env["faces"] if represented.issuperset(f) and set(w).isdisjoint(f)]
                for f in extras:
                    for mask in range(16):
                        if mask.bit_count()%2==0:
                            c.cl.append([-(e+1) if mask>>j&1 else e+1 for j,e in enumerate(f)])
                direct["clauses"](c,w,faces,stars,{"base_geometry":geom,"added_odd_faces":len(extras)})
                bits=(f"p cnf {c.n} {len(c.cl)}\n"+"".join(" ".join(map(str,cl))+" 0\n" for cl in c.cl)).encode()
                proof=gzip.decompress(z.read(f"{i}.gz"))
                assert sha(bits)==rec["cnf"] and sha(proof)==rec["proof"]
                (out/"formula").write_bytes(bits)
                (out/"proof").write_bytes(proof)
                proc=subprocess.run([str(out/"checker"),"formula","proof"],cwd=out,capture_output=True)
                assert proc.returncode==0 and b"s VERIFIED" in proc.stdout
                checks.append([i,sha(bits),sha(proof),len(proof)])
    result.update(physical_shapes=dict(sorted(parities.items())),word_sha256=sha(data),proof_archive_sha256=book["archive_sha256"],
                  physical_encoder_sha256=sha(src),c_checker_sha256=sha(csrc),proofs=len(checks),
                  proof_bytes=sum(r[-1] for r in checks),index_digest=sha(json.dumps(checks,separators=(",",":")).encode()),
                  square_counts_per_graph=[1792,53,16,28,9])
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    return result,dict(cpu_seconds=round(time.process_time()+sum(child[:2]),3),wall_seconds=round(time.monotonic()-then,3),
                       max_RSS_KiB=max(child.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--record",action="store_true")
    checked,cost=run()
    out=HERE/"audit.json"
    obj=json.loads(json.dumps({"checked":checked,"cost":cost}))
    if cli.parse_args().record:out.write_text(json.dumps(obj,indent=2)+"\n")
    else:assert json.loads(out.read_text())["checked"]==obj["checked"]
    print(json.dumps(obj))

