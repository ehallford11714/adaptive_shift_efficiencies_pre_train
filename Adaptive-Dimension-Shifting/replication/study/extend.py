"""Secondary refresh-period audit. Adds 72 seed/configurations for the 1,000x test.
Only run the additional paths for as long as the hypothesized saving is feasible.
No change to train.py or the schedules used for the original trajectories.
"""
from pathlib import Path
import argparse,sys
import replay
import train as tr

primary=tr.runs
def grid(seed):
    for w in tr.OPTS:
        for k in [1,10,100,1000]:
            for m in ('adaptive','random'):
                yield seed,w,m,k
def extra(seed):
    original=set(primary(seed))
    for cfg in grid(seed):
        if cfg not in original:yield cfg
if __name__=='__main__':
    # replay.main skips borrowed fixed prefixes for which no switch can occur.
    tr.runs=extra
    replay.main()
