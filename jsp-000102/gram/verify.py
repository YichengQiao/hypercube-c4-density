"""Verify the square- and vertex-rooted Gram tangent bound with exact integer arithmetic."""
from array import array
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import lcm
from hashlib import sha256
import json
import sys
from time import process_time,perf_counter
from gram_features import HERE,SOURCE,histogram_rows,weights


def charge(witness):
    assert sys.byteorder=="little"
    dims=[240,212,187,190,170,9]
    ww=weights()
    W=lcm(*(w.denominator for w in ww))
    charges=[[0]*d for d in dims]
    for j,suffix in enumerate(("","-first","-second")):
        raw=(SOURCE/("factors"+suffix+".bin")).read_bytes()
        expected=json.loads((SOURCE.parent/"SOURCE_SHA256.json").read_bytes())
        assert sha256(raw).hexdigest()==expected["factors"+suffix+".bin"]
        entries=array("q")
        entries.frombytes(raw)
        offset=0
        for t,d in enumerate(dims):
            y=witness[t][j]
            assert len(y)==d and all(type(v)==int for v in y)
            norm=sum(v*v for v in y)
            for i in range(d):
                row=entries[offset+i*d:offset+(i+1)*d]
                tangent=2*sum(v*b for v,b in zip(y,row))-norm
                charges[t][i]+=int(W*ww[j])*tangent
            offset+=d*d
        assert offset==len(entries)
    score={}
    for h,row in histogram_rows():
        score[h]=sum(count*charges[t][i] for t,counts in enumerate(row) for i,count in counts.items())
    return score,48*W*2**62


def calibrate(minimum,D,U,ambient):
    best=U
    line=None
    for i,vi in minimum.items():
        for j,vj in minimum.items():
            if i>=j: continue
            slope=F(vj-vi,j-i)
            intercept=vi-slope*i
            if D+ambient*slope<=0 or any(r<intercept+slope*k for k,r in minimum.items()): continue
            bound=(D*U-intercept)/(D+ambient*slope)
            if bound<best:
                best=bound
                line=(i,j,intercept,slope)
    assert line is not None
    return best,line


def dec(x):
    with localcontext() as ctx:
        ctx.prec=45
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def main():
    t,wall=process_time(),perf_counter()
    score,D=charge(json.loads((HERE/"witness.json").read_bytes()))
    minimum={e:min(r for h,r in score.items() if h.bit_count()==e)
             for e in {h.bit_count() for h in score}}
    U=F(json.loads((SOURCE/"receipt.json").read_bytes())["upper_fraction"])
    bound,(i,j,A,B)=calibrate(minimum,D,U,12)
    result={"upper":str(bound),"decimal":dec(bound),"inherited_upper":str(U),"gain":dec(U-bound),
            "touches":[i,j],"intercept":str(A),"slope":str(B),"denominator":str(D),
            "witness_sha256":sha256((HERE/"witness.json").read_bytes()).hexdigest(),
            "score_by_representative":{str(h):str(r) for h,r in score.items()},
            "cpu_seconds":round(process_time()-t,3),"wall_seconds":round(perf_counter()-wall,3)}
    (HERE/"three-replay.json").write_text(json.dumps(result,indent=2)+"\n")
    print(result["decimal"],"gain",result["gain"],"touching edge counts",result["touches"])


if __name__=="__main__": main()
