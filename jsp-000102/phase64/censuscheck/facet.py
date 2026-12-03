"""Independent full physical lookup of the three perpendicular dense six-faces in the 302 chart."""
from gluing import *
def main(save):
    t=cpu();obj=json.loads((P/"facet302.json").read_bytes())
    atlas=json.loads(gzip.decompress((P/"atlas132.json.gz").read_bytes()))["graphs"]
    inp="".join(" ".join(map(str,[r[6],*r[:6]]))+"\n" for r in atlas).encode()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"boards"
        sp.run(["g++","-O3","-march=native","-std=c++20",D/"facet.cpp","-o",exe],check=True,capture_output=True)
        p=sp.run([exe],input=inp,capture_output=True,check=True)
    actual=[list(map(int,line.split())) for line in p.stdout.splitlines()]
    assert sorted(actual)==sorted(obj["rooted_boards"]) and len({tuple(g) for g in actual})==len(actual)==56
    counts=list(map(int,p.stderr.split()));assert counts==[3375360,*obj["totals"][2:4],56]
    # Check all 672 squares per labelled Q7 against opposite vertex diagonals and
    # count the fourteen facet sizes directly from all 448 physical edges.
    axes_cache=[]
    for g in actual:
        d=sorted(w.bit_count() for w in g);assert d==[38,42,42,42,46,46,46]
        H={(x,x^(1<<j)) for j in range(7) for x in range(128)
                  if not x>>j&1 and g[j]>>((x&((1<<j)-1))|((x>>(j+1))<<j))&1}
        assert len(H)==302
        checks=0
        for x in range(128):
            for y in range(x+1,128):
                if x&y!=x or (x^y).bit_count()!=2:continue
                v=(x^y)&-(x^y);a=x^v;b=y^v
                assert not {(x,a),(x,b),(a,y),(b,y)}<=H;checks+=1
        assert checks==672
        sides=sorted(sorted(sum((x>>j&1)==s==(y>>j&1) for x,y in H) for s in (0,1)) for j in range(7))
        assert sides==[[128,128]]*3+[[128,132]]*3+[[132,132]]
        axes_cache.append(sides)
    result=dict(labelled_six=counts[0],horizontal_compatible_boards=counts[1],three_catalogue_faces=counts[2],rooted_answers=counts[3],
                physical_facet_pairs=axes_cache[0],sorted_words_sha256=sha256(json.dumps(sorted(actual),separators=(',',':')).encode()).hexdigest())
    finish("boards302",result,dict(cpu_s=round(cpu()-t,3),peak_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),save)
    print(result,round(cpu()-t,3),flush=True)
if __name__=="__main__":main("--record" in sys.argv)
