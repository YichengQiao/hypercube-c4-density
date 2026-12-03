from big import root,sys
sys.path.insert(0,str(root/'phase79/general'))
from replay import word,edges,stars
Eset=set(edges)
from itertools import combinations
def find(row):
 row=[(e//8,e//8^(1<<(e%8)))for e in row]
 for a,b in combinations(range(8),2):
  p=[a,b]+[x for x in range(8) if x not in (a,b)]
  for t in row[0]:
   def f(x):return sum(((x^t)>>j&1)<<k for k,j in enumerate(p))
   S=[tuple(sorted((f(i),f(j)))) for i,j in row]
   if set(S)<=Eset and int(word(S)).bit_count()==len(row):return [word([e]) for e in S]
