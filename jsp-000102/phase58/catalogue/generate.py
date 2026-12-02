"""Bind the exact packed Lean repair to each physical certificate group."""
from pathlib import Path
import gzip,hashlib,json
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
def read(p):return json.loads(p.read_bytes())

def generate():
    old=J/"phase57/extension"
    raw=gzip.decompress((J/"phase56/ledger/remaining.txt.gz").read_bytes())
    assert hashlib.sha256(raw).hexdigest()=="64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea"
    rows=[list(map(int,x.split())) for x in raw.splitlines()]
    meth=read(old/"intersections.json")
    tags={r:("completedParity" if r==2061 else "supplement") for r in meth["prior_four_transversal"]}
    tags[401]="row401"
    for parent,name in [(old/"full-manifest.json","endpoints"),(J/"phase58/closure/corner-manifest.json","corners")]:
        for rec in read(parent)["cases"]:
            if rec["status"]=="UNSAT":
                i=rec["row"];assert i not in tags and rec["support"]==rows[i]
                tags[i]=name
    assert len(tags)==560
    out=["import Batch","namespace Manifest58",
         "inductive Method | supplement | completedParity | row401 | endpoints | corners deriving DecidableEq, BEq",
         "structure Entry where","  index : Nat","  repair : Nat","  method : Method",
         "  deriving DecidableEq, BEq","end Manifest58",""]
    (HERE/"ManifestEntry.lean").write_text("\n".join(out),encoding="utf8")
    names=[]
    for start in range(0,len(rows),256):
        k=start//256
        mod=f"Manifest{k:02}";names.append(mod)
        sub=f"Q8Batch.S{k:02}"
        out=["import ManifestEntry",f"import BatchData{k:02}",f"namespace Manifest58.M{k:02}",
            "set_option maxRecDepth 60000","set_option maxHeartbeats 5000000"]
        blocks=[]
        for lo in range(start,min(len(rows),start+256),16):
            b=(lo-start)//16;n=f"b{b:02}";blocks.append(n)
            selected=[]
            for i in range(lo,min(lo+16,len(rows))):
                if i not in tags:continue
                val=sum(e<<(11*j) for j,e in enumerate(rows[i]))
                selected.append(f"⟨{i},{val},.{tags[i]}⟩")
            out.extend([f"def {n} : List Entry := ["+",".join(selected)+"]",
                 f"theorem {n}ok : {sub}.{n}.filter Q8Batch.admitted = {n}.map Entry.repair := by decide +kernel"])
        out += ["def items := "+" ++ ".join(blocks),
            f"theorem ok : {sub}.rows.filter Q8Batch.admitted = items.map Entry.repair := by",
            "  simp only ["+",".join([sub+".rows","items","List.filter_append","List.map_append"]+[b+"ok" for b in blocks])+"]",
            f"end Manifest58.M{k:02}",""]
        (HERE/(mod+".lean")).write_text("\n".join(out),encoding="utf8")
    out=["import BatchCatalogue"]+["import "+n for n in names]+["namespace Manifest58","open Q8Batch",
        "set_option maxRecDepth 60000","def manifest := "+" ++ ".join(f"M{i:02}.items" for i in range(14)),
        "theorem coverage : ledger.filter admitted = manifest.map Entry.repair := by",
        "  simp only ["+",".join(["ledger","manifest","List.map_append","List.filter_append"]+[f"M{i:02}.ok" for i in range(14)])+"]",
        "theorem methodCounts :",
        "    (manifest.countP (fun e => e.method == .row401),",
        "     manifest.countP (fun e => e.method == .endpoints),",
        "     manifest.countP (fun e => e.method == .corners),",
        "     manifest.countP (fun e => e.method == .supplement),",
        "     manifest.countP (fun e => e.method == .completedParity)) = (1,183,349,26,1) := by decide +kernel",
        "theorem routes (w : Nat) (hm : w∈ledger) (g : Q8PlaneParity.Graph)",
        "    (hh : Q8ProfileCertificate.FamilyMatch (toggle (unpack 15 w)) g) (ha : Q8PlaneParity.isA g) :",
        "    ∃ e ∈ manifest, e.repair=w := by",
        "  have ok : admitted w=true := by",
        "    cases h : admitted w with",
        "    | true => rfl","    | false => exact False.elim (ledger_excludes w hm h g hh ha)",
        "  have h : w ∈ ledger.filter admitted := List.mem_filter.mpr ⟨hm,ok⟩",
        "  rw [coverage] at h","  exact List.mem_map.mp h",
        "#print axioms Manifest58.coverage","#print axioms Manifest58.routes","end Manifest58",""]
    (HERE/"ManifestCoverage.lean").write_text("\n".join(out),encoding="utf8")
if __name__=="__main__":generate()



