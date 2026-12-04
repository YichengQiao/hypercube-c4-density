from bank import *
s=(U/'groups.py').read_text()
s=edit(edit(edit(s,"'50'","'52'"),'data(),100','data(),104'),'    cc(t,\'grp\',s)',"    cc(t,'grp',s.replace('#include \"groups.cpp\"',(U/'groups.cpp').read_text()))")
exec(s)
