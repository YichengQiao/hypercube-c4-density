"""Read-only, selected stage-50/51/53/59 replay entry points."""
CORE = [
    ('ledger53','phase53/finite',['replay.py','--ledger']),
    ('adjacent_primary','phase59/adjacent',['replay.py','--geometry']),
    ('adjacent_independent','phase59/adjacent',['independent.py']),
]
HISTORY = [
    ('two_minimum_nine_splits','phase50/finite',['replay.py']),
    ('fourteen_thirty','phase51/finite',['replay.py']),
    ('shape53_short','phase53/finite',['blind.py']),
    ('shape53_far','phase53/finite',['blind.py','--far']),
    ('terminal53_short','phase53/finite',['run.py','audit']),
    ('terminal53_far','phase53/finite',['sub.py','far','audit']),
]
DEEP53 = [
    ('primary53_four_parameters','phase53/finite',['run.py','geometry']),
    ('separate53_four_parameters','phase53/finite',['run.py','separate']),
    ('primary53_distant','phase53/finite',['sub.py','distant','geometry']),
    ('separate53_distant','phase53/finite',['sub.py','distant','separate']),
    ('primary53_far','phase53/finite',['sub.py','far','geometry']),
    ('separate53_far','phase53/finite',['sub.py','far','separate']),
    ('roles53_short_10','phase53/finite',['run.py','screen']),
    ('roles53_short_22','phase53/finite',['run.py','screen','--depth','22','--previous','10']),
    ('roles53_far_10','phase53/finite',['sub.py','far','screen']),
    ('roles53_far_22','phase53/finite',['sub.py','far','screen','--depth','22','--previous','10']),
]
