"""Apply a lower bound on the three old kernel slacks to Zhou et al.'s November 29 gamma."""
from decimal import Decimal,localcontext
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
from math import gcd
from pathlib import Path
from zipfile import ZipFile
import json
import sys
import time

HERE=Path(__file__).resolve().parent
JSP=HERE.parents[1]
S=1<<46
D=1680*S
def dec(x):
    with localcontext() as ctx:
        ctx.prec=55
        return str(Decimal(x.numerator)/Decimal(x.denominator))

def inputs():
    raw=HERE.parent/"latest/.cache/asymptotic-certificate.zip"
    assert sha256(raw.read_bytes()).hexdigest()=="d38818acdf55339ec975dd724c90c6fdfec9d15d6ae47f3c0b32935758e58e67"
    with ZipFile(raw) as z:
        local=json.loads(z.read("local.json"))
        transfer=json.loads(z.read("transfer.json"))
        with ZipFile(BytesIO(z.read("parent.zip"))) as parent:
            for tag in ("","-first","-second"):
                for name in ("q128"+tag+".bin","factors"+tag+".bin"):
                    assert parent.read(name)==(JSP/"rounding/source"/name).read_bytes()
            for name in ("cop_terms_general.txt","cubic_terms.txt"):
                assert parent.read(name)==(JSP/"rounding/source"/name).read_bytes()
            magic,a,b,d,_,_=parent.read("gamma-factors.txt").splitlines()[0].split()
            assert magic==b"FULL_FLAGS_V1"
            alpha,beta=F(int(a),int(d)),F(int(b),int(d))
    delta=json.loads((HERE.parent/"latest/.cache/asymptotic/delta.json").read_bytes())
    assert int(transfer["floor_used"])==local["T"]
    B=int(transfer["floor_used"]);t=F(transfer["scale"]);s=local["slope"];I=delta["inter"]
    assert t>0 and D-t*s>0
    U=(B+t*F(I,32*S))/(D-t*s)
    assert U==F(delta["bound"])
    old=json.loads((JSP/"rounding/source/receipt.json").read_bytes())
    w=[F(old[k+"_m"],old[k+"_d"]) for k in ("first","second","top")]
    theta,y,h=w
    old_weights=[(1-theta)*(1-y*h),theta*(1-y*h),y*h]
    new_weights=[(1-alpha-beta)*(1-theta),(1-alpha-beta)*theta,alpha]
    assert sum(old_weights)==1 and sum(new_weights)+beta==1
    return U,B,t,s,I,old_weights,new_weights

def main():
    start=time.process_time()
    U,B,t,s,I,old,new=inputs()
    ratio=min(a/b for a,b in zip(new,old))
    prior=json.loads((JSP/"gram/cop/replay.json").read_bytes())
    norm=F(prior["denominator"]);C=F(prior["intercept"]);L=F(prior["slope"])
    assert all(F(value)>=C+int(e)*L for e,value in prior["minimum_by_edge_count"].items())
    extra=D*ratio/norm
    result=(B+t*F(I,32*S)-extra*C)/(D-t*s+12*extra*L)
    assert D-t*s+12*extra*L>0 and result<U
    out=dict(author_bound=str(U),author_decimal=dec(U),old=list(map(str,old)),new=list(map(str,new)),
        ratio=str(ratio),upper=str(result),decimal=dec(result),reduction=dec(U-result),cpu_s=time.process_time()-start)
    if "--save" in sys.argv:(HERE/"transfer.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out))
if __name__=="__main__":main()
