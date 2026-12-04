from bank import *
s=(U/'control.py').read_text().replace("(D/'groups.cpp')","(U/'groups.cpp')").replace(
  "src.replace('#include \"groups.cpp\"',(D/'control.cpp').read_text()",
  "edit(src,(U/'groups.cpp').read_text(),(U/'control.cpp').read_text().replace('50','52').replace('100','104')")
exec(s)
