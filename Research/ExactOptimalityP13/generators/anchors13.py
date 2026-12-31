"""Anchors of the p = 13 labeling: the twelve handoff anchors rounded to 1/100000 (so that they are integers at the
certificate scale 12800000 = 128 * 100000), exact pairwise separation checked here."""
from fractions import Fraction as Fr
D = 100000
A = [(100000, 66667), (40000, 100000), (40000, 33333), (80000, 33333), (0, 33333), (60000, 66667), (20000, 66667),
     (100000, 0), (60000, 0), (20000, 0), (80000, 100000), (0, 100000)]
SEP = min((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 for i, a in enumerate(A) for b in A[:i])
TH = Fr(377572977, 10**10)          # squared-radius threshold THq of the far field
assert 4 * TH < Fr(SEP, D * D)
PI = [A.index((D - x, D - y)) for x, y in A] + [12]
AF = [(Fr(x, D), Fr(y, D)) for x, y in A]
if __name__ == '__main__': print('separation', SEP, '/ 10^10; 4 THq =', float(4 * TH), 'inversion relabeling', PI)
