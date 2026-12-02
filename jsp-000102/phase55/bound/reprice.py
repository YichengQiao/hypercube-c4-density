"""Lower bound for the price of the ineligible facets of each near-flat seven-cube."""
import json, sys, time
from floor import HERE, J, read
sys.path.insert(0,str(J/"phase18/geometry"))
import seven_cut as geom
from six import four_scores,q4restrictions

def calculate():
    cap=80000000000000
    costs=four_scores()
    four=q4restrictions()
    sides=geom.shadows(7)
    classes=read("phase55/flat/gap.json")["checked"]["classes"]
    results={}
    for d in (2,3,4,5):
        records=[]
        for row in classes[str(d)]:
            word=int(row["word"],16)
            fees=[]
            for _,proj,_ in sides:
                side=geom.move(word,proj)
                fees.append(2*sum(costs.get(t(side),cap) for _,_,t in four))
            records.append([row["word"],sum(sorted(fees)[:d])])
        results[str(d)]=records
    return results

if __name__=="__main__":
    start=time.process_time()
    data=calculate()
    f=HERE/"reprice.json"
    if "--record" in sys.argv:f.write_text(json.dumps({"checked":data},indent=2)+"\n")
    else:assert read(f)["checked"]==data
    print({d:min(n for h,n in ls) for d,ls in data.items()},time.process_time()-start)
