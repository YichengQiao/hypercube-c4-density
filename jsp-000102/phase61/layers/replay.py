"""Offline replay of the labelled facets, actual edge lists and matching bounds."""
import argparse
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--physical', action='store_true', help='check the seeds, orbit counts and deposited edge lists')
    mode.add_argument('--full', action='store_true', help='also repeat the primary construction, trades and pairing')
    parser.add_argument('--library', action='store_true', help='compare the hash-locked earlier project collections')
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    jobs = ['audit.py']
    if not args.physical:
        jobs.extend(['independent.py', 'stack_audit.py'])
    if args.full:
        jobs.extend(['find.py', 'pair.py', 'stacks_scan.py', 'trade_scan.py', 'negative.py'])
    if args.library:
        jobs.append('library.py')
    for job in jobs:
        subprocess.run([sys.executable, '-B', str(directory / job)], check=True, cwd=directory)
    print('Verified ' + ', '.join(jobs))


if __name__ == '__main__':
    main()
