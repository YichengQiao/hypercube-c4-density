from geo import *
labels=[str(10*z+n)for z in (2,3) for n in range(2,7)]
s=(J/'phase89/vertical/solve.py').read_text()
exec(replace(s,"['34','35','36','24','25','26']","labels"))
