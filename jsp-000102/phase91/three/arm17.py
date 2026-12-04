from pathlib import Path
s=(Path(__file__).resolve().parents[1]/'unit/plans.py').read_text()
exec(s.replace("P/'words.gz'","P/'tri.gz'").replace("['checked']['words']","['checked']['words']['17']"))
