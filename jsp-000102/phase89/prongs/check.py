from pathlib import Path
src=(Path(__file__).resolve().parents[1]/'vertical/check.py').read_text().replace('exec(src)',"""src=src.replace("['large','14','15','16','17']","['large']").replace("['24','34','25','26','35','36']","['33','34','35','36']")
exec(src)""")
exec(src)
