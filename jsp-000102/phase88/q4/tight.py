"""Stronger independent-neighbor price computation. Data/physics unchanged."""
import inspect
import search
first = {14,73,6,174,43,44,57,126,56,103,45,12,41,118,164,52,107,109,168,150,141,116,143,88,28,46,34,108,0,105,170,166,58,124,154,156,79}
def source():
 s=search.source()
 x=b'maxscore=initial;break;'
 assert s.count(x)==1
 s=s.replace(x,b'maxscore=max(maxscore,43-u.score-t.L[o^1]-t.L[o^2]);break;')
 return s.replace(b'30000',b'220000')
def worker(k):return search.source()if k in first else source()
def group():
 raw=inspect.getsource(search.sweep.run)
 x='params[0][j][:4]'
 assert raw.count(x)==1
 raw=raw.replace(x,'(params[0][j][params[0][j][5].index(2)] if 2 in params[0][j][5] else params[0][j][0])')
 exec(raw,search.sweep.__dict__)
