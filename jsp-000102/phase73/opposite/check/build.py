from pathlib import Path
import subprocess,sys
D=Path(__file__).resolve().parent
s=(D.parents[2]/'phase72/bulk/alternative.cpp').read_text()
src=s[:s.index('struct Data{')]+s[s.index('struct Result{'):s.index('#ifdef GPU')]+(D/'check.cpp').read_text()
subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-I'+sys.argv[1],'-L/usr/lib/wsl/lib','-lcuda','-o',sys.argv[2]],input=src.encode(),check=True)
