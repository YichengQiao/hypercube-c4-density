"""Run the marked-low census, optionally reconstruct all near boards and rerun the far scan."""
from pair import *
def audit():
 def check(f):return load(D/(f+".json"))["checked"]
 qs=[q for q in load(J/"phase73/near246/screen.json")["checked"]["remaining"] if q[0]==37]
 low=check("coresfull")["rows"]
 assert list(map(sum,zip(*[r[5:]for r in low])))==[4288116,32923653120,2351705,18024464640]
 assert [r[:5]+[r[6]+r[8]]for r in low]==check("survey")["quota"]
 impossible=[i for i,q in enumerate(qs) if not any(sorted(a-b for a,b in zip(q[1:],p)) in [r[:5] for r in low] for p in set(itertools.permutations([21]*4+[23])))]
 assert len(qs)==9 and impossible==[0]
 totals=[]
 for s in range(1,9):
    q=qs[s][1:]+[37]
    row,=check(f"pair1_{s}")["rows"]
    c=check(f"c{s}-13")
    f=check(f"farc{s}-13")
    b=load(D.parent/f"low/c{s}.json.gz")["checked"]
    other=b["rows"][str(s)]
    assert len(b["rows"])==1 and other["q"]==q and b["step"]==1
    assert c["sha"]==b["source"]==f["input"]
    assert row[0]==s and row[4]==c["stat"][0] and row[5]==sum(c["stat"][1:4])
    assert row[6]%7680==0 and f["rows"]==other["n"]==c["stat"][6]
    assert f["sums"]==other["stats"][-3:] and not other["left"] and not f["missing"] and f["sums"][-1]==0
    totals.append([row[4],row[6]//7680,c["stat"][5],f["rows"],*f["sums"]])
 print("paired, orbits, expanded, boards, 43-test, 37-test, unresolved",list(map(sum,zip(*totals))),flush=True)
def run(o):
 audit()
 if o.ledger:return
 def call(name,*args):subprocess.run([sys.executable,"-B",str(D/(name+".py")),*map(str,args)],check=True)
 with tempfile.TemporaryDirectory()as td:
    p=o.work or Path(td)
    if o.work:p.mkdir(parents=True,exist_ok=True);assert not any(p.iterdir()),"use an empty work directory"
    call("survey");call("cores",p)
    if o.geometry or o.full:
        for s in range(1,9):
            call("pair",p,"--sector",s,"--cap",240,*(["--group"]if s in (4,5,8)else []))
            call("compress",p,s,"--cap",240)
            if o.full:
                call("far128",p,s,"--cap",o.cap,"--include",o.include,*(["--ptx",o.ptx]if o.ptx else []))
if __name__=="__main__":
 p=argparse.ArgumentParser()
 for fld in ["ledger","geometry","full"]:p.add_argument("--"+fld,action="store_true")
 p.add_argument("--work",type=Path);p.add_argument("--ptx",type=Path)
 p.add_argument("--cap",type=int,default=2400)
 p.add_argument("--include",default="/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include")
 run(p.parse_args())
