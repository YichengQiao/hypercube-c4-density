"""Reprice all three completed cutoff branches and classify their isometry orbits."""
import json, sys, time
from window import HERE, J, LIMIT, C, geom, six

def catalogue():
    _,_,five=six.catalogue()
    four=six.four_scores()
    regions=six.q4restrictions()
    f=geom.shadows(6)
    labels={}
    classes=[]
    old=json.loads((J/"phase18/geometry/summary-7c.json").read_bytes())["checked"]["classes"]
    for idx,case in enumerate(("zero","one","two")):
        rows=json.loads((HERE/(case+".json")).read_bytes())["checked"]["rows"]
        for fee,word in rows:
            assert 2*sum(four.get(extract(word),C) for _,_,extract in regions)==fee<=LIMIT
            assert six.no_squares(6,word)
            low=[geom.move(word,position) in five for _,position,_ in f]
            opposite=sum(a and b for a,b in zip(low[::2],low[1::2]))
            assert sum(low)>=5 and min(2,opposite)==idx
            if word in labels:continue
            orbit=six.orbit(6,word)
            assert labels.keys().isdisjoint(orbit)
            labels.update(dict.fromkeys(orbit,fee))
            classes.append([fee,min(orbit),len(orbit),word.bit_count(),opposite])
    classes.sort()
    assert [r for r in classes if r[0]<=7*C]==old
    new_traces=sorted({geom.move(row[1],t).bit_count() for row in classes if row[0]>7*C for _,t,_ in f})
    return dict(cutoff=LIMIT, classes=classes, labelled=len(labels),new_five_edge_counts=new_traces,
                first_above_7C=min(r[0] for r in classes if r[0]>7*C))

if __name__=="__main__":
    start=time.process_time()
    data=catalogue()
    path=HERE/"catalogue.json"
    if "--record" in sys.argv:path.write_text(json.dumps({"checked":data},indent=2)+"\n")
    else:assert json.loads(path.read_bytes())["checked"]==data
    print(len(data["classes"]),data["labelled"],data["classes"][-1],round(time.process_time()-start,3))
