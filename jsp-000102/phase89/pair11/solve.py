from geo import *
s=(D.parent/'vertical/solve.py').read_text()
exec(replace(s,"['34','35','36','24','25','26']","['23','24','25','26']"))
