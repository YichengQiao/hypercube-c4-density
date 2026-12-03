from geo import *
s=(V/'solve.py').read_text()
s=edit(s,"{'large':['35','36','25','26'],'single':['15','16','17']}","{'all':['24','25','26','34','35','36']}")
s=edit(s,"if base=='single':","if base=='all':\n        sys.path.append(str(V))")
exec(s)
