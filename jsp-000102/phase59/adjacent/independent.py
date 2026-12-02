"""Use the second fixed-shore placement implementation from phase 53."""
import inspect
import os
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
J = HERE.parents[1]
env = runpy.run_path(str(J / "phase53/finite/blind.py"), run_name="independent_fixed_shore")
text = inspect.getsource(env["main"])
for before, after in (
    ("(w[0]^w[1]).bit_count()>=3", "(w[0]^w[1]).bit_count()==1"),
    ("costs.extend(profile(W))", "pass"),
    ("root=P/'far' if far else P", "root=HERE"),
    ("if far:result['upper_anchor_degree_counts']=costs", "assert not costs"),
):
    assert text.count(before) == 1
    text = text.replace(before, after)
env["HERE"] = HERE
exec(compile(text, "<adjacent-fixed-shore>", "exec"), env)
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
env["main"]("--record" in sys.argv, True)
