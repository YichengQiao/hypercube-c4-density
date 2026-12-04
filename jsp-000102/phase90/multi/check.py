from pathlib import Path
d=Path(__file__).resolve().parents[2]
src=(d/'phase89/vertical/check.py').read_text().replace('exec(src)',"""src=src.replace("['large','14','15','16','17']","['large']").replace("['24','34','25','26','35','36']","[str(10*z+n)for z in(2,3)for n in range(2,7)]")
exec(src)""")
exec(src)
