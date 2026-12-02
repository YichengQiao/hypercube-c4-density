"""Low-cost search for constants; only the final rational witness is needed for replay."""
from terminal import F, inputs, terminal
from functools import lru_cache
data=inputs()
@lru_cache(None)
def score(a,b):
    try:
        return F(terminal(a,data,b)["upper"])
    except AssertionError:
        return F(1)
old=F(3377249640394590,7)
best=(F(1),old,0)
for a in (old,450*10**12,460*10**12,470*10**12,480*10**12,490*10**12):
    for b in (i*10**14 for i in (0,1,3,5,7,9,11,13,15,18,21,25,28,31,35)):
        best=min(best,(score(a,b),a,b))
print("initial",best[1:],flush=True)
for sa,sb in [(2*10**12,5*10**13),(5*10**11,1*10**13),(10**11,2*10**12)]:
    a0,b0=best[1:]
    for i in range(-3,4):
        for j in range(-3,4):
            a,b=a0+i*sa,b0+j*sb
            if b>=0:best=min(best,(score(a,b),a,b))
print("verified candidates",score.cache_info(),best[1:],-(-best[0].numerator*10**18//best[0].denominator))
