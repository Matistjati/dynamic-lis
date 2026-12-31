"""merge.py of the curve, with the lists of the short proof beside those of the curve: python3 short_merge.py [--planted NAMES] RAW...  (in the folder for the output)
Lists here: short_known.txt (complaints) and short_read.txt (WRAPS, GROWS, PAIRS, CARRIES, GIVEN, NUMBER), each line with a reason."""
import os, sys
C = os.path.dirname(os.path.abspath(__file__)); M = '../../Checks/Curve/merge.py'
os.execv(sys.executable, [sys.executable, M, '--also', os.path.join(C, 'short')] + sys.argv[1:])
