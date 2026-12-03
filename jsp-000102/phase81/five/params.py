def rows():
 for v in [5,7]:
  for a in (range(18,25,2) if v==5 else range(16,23,2)):
   b=53-v-a
   for z in range(3):
    for x in range(max((15-v)//2,(a+5)//6),16-z-max((15-v)//2,(b+5)//6)):
     y=15-x-z
     if a==b and x<y: continue
     # larger word first; lower defect if tied
     yield (v,z,x,y,a,b) if x>=y else (v,z,y,x,b,a)

