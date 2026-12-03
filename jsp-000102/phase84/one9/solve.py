from geo import *
s=(V/'solve.py').read_text()
s=edit(s,"{'large':['35','36','25','26'],'single':['15','16','17']}","{'single':['14','15','16','17']}")
exec(s)
