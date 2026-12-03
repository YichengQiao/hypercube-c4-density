"""Shared physical graph catalogue and exact cell capacities for the extension audit."""
from pathlib import Path
import sys,gzip,json,itertools,collections
D=Path(__file__).resolve().parent
F=D.parents[1]/'phase64'
sys.path.insert(0,str(F/'censuscheck'))
import layout302 as L
caps={w:z for w,*z in json.loads(gzip.decompress((F/'census/conditional-prices.json.gz').read_bytes()))}
roots=[tuple(s[:7]) for s in json.loads((F/'census/facet302.json').read_bytes())['classes']]
