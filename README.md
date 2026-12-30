# A limit on Condorcet grades from rare marks

Fix a distance cutoff $m\ge 1$ and a row of ordered grades $u_0,\ldots,u_m$.
Mark vertices in an acyclic directed graph. A vertex gets the grade of its
shortest distance to a mark along outgoing edges, truncated at $m$. Use
$t=u_m$ also when no mark is reachable. A larger grade wins.

A challenger at the root faces its four children. A strict win earns one,
a loss zero, and a tie for best with $k$ children earns the corresponding
credit in this table.

| $k$ | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| Credit | 1 | $3/4$ | $8/13$ | $1/2$ |

There is one graph for each cutoff on which **every** such row fails to
improve on half to first order in the mark probability. A nonconstant
row strictly loses. The same graph works for all mixtures at that cutoff.
It has maximum outdegree four.

The credits are optimistic allowances for a particular local test.
For context, see the [grade table construction](https://hexagonmath.org/pdf/2611.00898v1)
and [Song, Nguyen and Lin, Theorem 1](https://arxiv.org/abs/2506.22133).
Their bounds for two and three rivals are $3/4$ and
$1-2/(3\sqrt{3})<8/13$. Four-way ties here receive the target value.
The graph does not settle whether every election has a four-member
Condorcet winning set.

## A graph with two shared subtrees

* The root points to $A,B,C,D$.
* Both $A$ and $B$ point to both $C$ and $D$.
* When $m\ge2$, both $C$ and $D$ point to four fresh vertices each.
  From these eight vertices grow disjoint binary trees. Stop at distance
  $m$ from the root.

Consider all placements of **one** mark. For a mark at distance $j\ge2$,
set $a=u_{j-1}$ and $b=u_j$. One of $C,D$ is at distance $j-1$, the
other cannot reach the mark, and both $A,B$ are at distance $j$.
The root has grade $b$ against $(a,b,b,t)$. This also describes
a mark on $C$ or $D$ with $j=1$. A mark on $A$ or $B$ gives
$(u_0,t,t,t)$ against $u_1$. A mark at the root gives four inactive
children against $u_0$.

Use $104$ times the excess over half. Write $L(x)$ for $-13,0,26$
according as $x$ is below, equal to, or above $t$. Let
$F(a,b)$ be the scaled score of $b$ against $(a,b,b,t)$ and
$E(a,b)$ the indicator of $a\ne t=b$. Then

$$
 F(a,b)+E(a,b)\le 2L(b)-L(a).
$$

If $b<t$, the root loses and the right side is at least $-52$.
If $b>t$, the two tied children cap the score at $26$, and the
right side is at least $26$. At $b=t$, the three possible left
sides are $13,0,-52$ in increasing order of $a$ relative to $t$.

The sum over the five placements at the root and its children
is at most $8L(u_1)-4E(u_0,u_1)$. For $u_1<t$ all four children as
marks give losses. For $u_1>t$ the two placements on $C,D$ each
earn at most $26$, so the sum is at most $3\cdot52+2\cdot26=208$.
When $u_1=t>u_0$ the sum is $-52+4\cdot12=-4$. Equality of all
three grades gives zero and $u_1=t<u_0$ gives $52-4\cdot52$.

There are $8\cdot 2^{j-2}$ placements at each distance $j\ge2$.
Multiplying the first inequality by these counts cancels successive
potential terms, ending at $L(t)=0$. Any nonconstant row returns to
$t$ at least once, so the scaled sum is at most $-4$. In ordinary
units this is a loss of at least $1/26$ in the sum over placements.

### Independent marks

Write $N=2^{m+2}-3$ for the vertex count. With independent mark
probability $p$, each one-mark placement has probability
$p(1-p)^{N-1}$. No mark gives zero excess. The probability of at
least two marks is at most $\binom N2p^2$. For every nonconstant
row the expected excess over half is at most

$$
 -\frac{p(1-p)^{N-1}}{26}+\frac{N(N-1)p^2}{4}.
$$

This is negative for $0<p\le 1/(8N^2)$ since
$(1-p)^{N-1}\ge 1-(N-1)p\ge7/8$ and $7/(8\cdot26)>1/32$.
A constant row scores exactly half. A shorter row can be padded
with its last grade. The restriction on $p$ matters. At $m=2$
and $p=1/2$, the row $(1,1,0)$ earns $219079/425984$ on this graph.
Run `python3 dense.py` for the exact count.

## A separate two-pattern test

Even granting full credit for a tie with two children, a stronger
profile-by-profile requirement cannot work. Use $5/8$ for three
and $1/2$ for four. Rescale excess by eight. Extend $u_{m+1}=u_m$.
Let $A_j,B_j$ be the scores of $u_j$ against the child grades at
distances $(j-1,j,j,j)$ and $(j-1,j,j,j+1)$. Write
$e_j=4\,\mathrm{sign}(u_j-u_{j-1})$ and
$S=4\,\mathrm{sign}(u_0-u_m)$.
The nine sign cases give

$$
 3A_j+B_j\le e_j-e_{j+1}-8\mathbf{1}_{e_j<0}.
$$

If any descent occurs, the penalty pays for $S+e_1\le8$.
Without a descent $S+e_1\le0$. Thus
$S+\sum_{j=1}^m(3A_j+B_j)\le0$ pointwise.
No mixture has positive means for both $S+4A_1$ and $S+4B_1$
and nonnegative means for every $A_j,B_j$ with $j\ge2$.

## Verification

`DistanceTable.lean` proves the score inequalities, the weighted
sums at every depth, the strict loss for any nonconstant row and
the two-pattern obstruction. The graph interpretation, probability
estimate and dense example are separate arguments. See
`Fork.strict` and `DistanceTable.mixture`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker DistanceTable
```
