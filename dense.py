"""Exhaust the 2^13 mark sets at m=2 and p=1/2 for grades (1,1,0)."""
from fractions import Fraction

graph = [[1, 2, 3, 4], [3, 4], [3, 4], [5, 6, 7, 8], [9, 10, 11, 12]]
credits = [1, 1, Fraction(3, 4), Fraction(8, 13), Fraction(1, 2)]
total = 0
for marks in range(1 << 13):
    grades = [any(marks & (1 << k) for k in [i, *children])
              for i, children in enumerate(graph)]
    root, *rivals = grades
    if root >= max(rivals):
        total += credits[rivals.count(root)]
score = Fraction(total, 1 << 13)
print(score)
assert score == Fraction(219079, 425984)
