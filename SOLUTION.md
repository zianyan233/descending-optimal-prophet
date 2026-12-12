# Descending order for scaled independent copies

**Two observations do not suffice for DP or for optimized single thresholds.** The same three-point distribution separates two observations from three in both problems. Fixed thresholds do reduce to two observations. DP and each threshold property are incomparable.

| Property | Necessary and sufficient test | Does $n=2$ suffice? |
| --- | --- | --- |
| DP | Two-variable stop-loss inequality (1) | No |
| Every fixed threshold | Concavity of $z\mapsto\log d(e^z)$ on its finite domain | Yes |
| Optimized single threshold | Countable integral test (6)–(7), with the closed form (8) for finite laws | No |

A threshold earns zero on a miss. Write $\mu=E X$, $B=\operatorname{ess\,sup}X$, and allow $B=\infty$. The zero law satisfies all the properties. All copies and all fresh tie coins are independent. We treat both a common tie probability and decisions that can depend on position.

## 1. The DP boundary

Define $d(t)=E(X-t)_+$, $F(t)=t+d(t)$ and $F_c(t)=cF(t/c)=t+d_c(t)$. Thus $d_c(t)=c d(t/c)$. For $S(t)=P(X>t)$ we have $d(t)=\int_t^\infty S(x)\,dx$ by integrating the positive part. In particular each $F_c$ is increasing in the weak sense, is 1-Lipschitz and dominates the identity.

**Exact test.** The following inequality on two real variables is necessary and sufficient. For all $r\ge1$ and $v\ge0$ require
$$
 d_r(v)-d_r(v+d(v))\ \le\ d(v)-d(v+d_r(v)).                 \tag{1}
$$
Equivalently, compare the integrals of $S(x/r)$ over $[v,v+d(v)]$ and $S(x)$ over $[v,v+d_r(v)]$, in that order. Rational arguments suffice by continuity. The two-observation test is just $v=0$, or
$$r E(\mu/r-X)_+\ \ge\ E(X-r\mu)_+.                         \tag{2}$$

Indeed the advantage of $a,b$ over $b,a$ is $F_a(F_b(v))-F_b(F_a(v))$. Expanding and dividing all scales and values by $b$ gives (1). A prefix preserves the weak inequality, so moving each largest remaining item to the front proves sufficiency. For necessity take $a\ge b>0$. If $F_b(v)=v$, it is also the identity above $v$, and the swap ties. Otherwise let $u_n=F_b^n(0)$. While $u_n<v$, each increment is at least $d_b(v)>0$. For $v>0$ choose $n$ with $u_n\ge v$ and append $n$ copies of scale $bv/u_n\le b$. Homogeneity makes their value exactly $v$. The proposed swap compares the descending order itself with a competitor. For $v=0$ use the empty suffix.

### Finite laws

Let $0\le x_1<\cdots <x_m$, all masses positive. Put $q_i=P(X<x_i)$, $m_i=E[X;X\ge x_i]$. The operator is the maximum of $v$ and the lines $c m_i+q_i v$, by choosing which upper set to accept. The two-item test needs only the ratios $1$ and $\mu/x_i\ge1$ for $x_i>0$. On the intervals cut out by these ratios the descending side $F_r(\mu)$ is affine and the reversed side $F(r\mu)$ convex. On the last ray the difference is concave and nonnegative eventually, since $F(r\mu)=r\mu$ eventually and $F_r(\mu)\ge r\mu$.

For general finite support an exact finite test is to maximize each reversed affine piece minus the maximum of all forward pieces over $r\ge1$, $0\le v\le B$. Use an auxiliary variable bounded above by every difference of that reversed piece and a forward piece. No larger continuation is relevant. For $i$ outer and $j$ inner the forward piece is $r m_i+q_i m_j+q_iq_j v$, the reversed one $m_i+r q_i m_j+q_iq_j v$, with $(m,q)=(0,1)$ allowed. This gives a rational linear program for rational data.

For two or three atoms the following are explicit boundaries.

* At most one positive atom always works.
* With precisely two positive levels $l<H$ and optional mass at zero, write $p=P(X=H)$, $q=1-p$. The exact condition is $pH\ge q\mu$. Without the zero atom this is $p^2H\ge q^2l$ and already follows from (2).
* For three atoms $l<m<H$ (allow $l=0$), require (2) and
$$pH\ge q E[X; X\ge m].                                    \tag{3}$$

To prove the last criterion, take $v<m$ sufficiently close to $m$ that $m<F(v)<H$ and $v>l$. For $r>1$ close enough to one both compositions choose the middle and upper levels inside and only the upper level outside. The difference is $(r-1)(pH-qm_2)$. Conversely examine the inner line of the reversed composition. If it takes all, the reversed value is $F(r\mu)$ and the forward one is at least $F_r(\mu)$. If either step skips all, monotonicity and domination of the identity suffice. In every remaining case the inner line has $j\ge2$ and the outer line $i\le3$. Using the very same pair of lines forward gains $(r-1)(m_i-q_i m_j)\ge0$ by (3). For two positive levels with or without zero the same argument works directly with $m_j\le\mu$, and the necessity argument uses $v$ just below $l$. The one-positive-level case follows from the same line comparison.

### A common separation at three observations

Take masses $(4,3,1)/8$ on $(0,1,3)$ and put $a=101/100$. For $x\ge y>0$,
$$ F_y(3x/4)\le F_x(3y/4)=3x/4+3y/8.$$
Indeed $F_y(v)=\max(v,3y/4+v/2,3y/8+7v/8)$ and each line satisfies the bound. But
$$V_{DP}(a,1,1)=2181/1600 < 4371/3200=V_{DP}(1,a,1).$$
This same law gives the threshold separation in Section 2. For DP the continuation $3/4$ makes the outer step reject the middle atom while the inner step accepts it.

## 2. Single thresholds

For $t>0$ write $p_\theta(t)=P(X>t)+\theta P(X=t)$ and $M_\theta(t)=E[X;X>t]+\theta tP(X=t)$. Here $\theta=0,1$ give the two deterministic conventions. The conditional mean at scale $c$ and threshold $u$ is $s=c M_\theta(u/c)/p_\theta(u/c)$ when active, and we use score 0 when inactive. Write $p=p_\theta(u/c)$ and $q=1-p$. The step is $ps+qv$. Independence gives the adjacent advantage
$$p_i p_j(s_i-s_j),                                          \tag{4}$$
regardless of the suffix. Thus decreasing score is optimal for a specified threshold. At $u=0$ the scores for a common coin are proportional to scale. One may always skip zeros when optimizing.

**Fixed thresholds.** For either deterministic convention, or any fixed common tie probability, the necessary and sufficient condition is that
$$ M_\theta(t)/(t p_\theta(t))=1+d(t)/(t p_\theta(t))          \tag{5}$$
be nonincreasing where active. Indeed $s=u$ times this ratio and every pair of cuts can be realized. Two observations suffice. Equivalently $z\mapsto \log d(e^z)$ is concave for $e^z<B$. Its right derivative is $-tP(X>t)/d(t)$ and its left derivative uses $\ge$. These follow from the tail integral. Concavity is equivalent to nonincreasing right derivatives here by local absolute continuity, or the secant criterion. A positive atom strictly below $B$ gives an upward jump of the derivative and of (5) between one-sided limits. Thus it defeats every common tie convention. In its absence the only possible positive atom is at $B$, where an active score ratio is 1. This proves equivalence across conventions. For position-dependent optimized ties at a fixed positive cut the same criterion works. Necessity uses two cuts away from atoms on either side of a strict violation, and sufficiency follows since a tie at the top of the support has score exactly $u$, so should be placed last among active scores and accepted there. At zero skip all ties.

**Optimized thresholds.** Here is an exact distributional test using a one-dimensional upper envelope. It involves no enumeration of permutations. The test can be restricted to a countable set of probes, as shown below. For any finite decreasing list of positive numbers $c_i$ define $p_i,q_i,s_i$ from the law as above. Compute
$$ A(u)=\sum_i p_i s_i\prod_{j<i}q_j,\qquad
 G(u)=\int_0^\infty\left(1-\prod_{i:s_i>z}q_i\right)dz.        \tag{6}$$
The latter is a step integral, or the sum of successive score gaps times one minus a product. Compute $L=\sup_{u\ge0} A(u)$ with the permitted tie choices. The exact test is
$$                        G(1)\le L.                        \tag{7}$$
Use every list and every allowed choice of ties at 1. For a prescribed common probability keep it unchanged on both sides. For an optimized common probability allow $0\le\theta\le1$ in both calculations. For separately chosen probabilities use just the vertices $\theta_i\in\{0,1\}$, since each ordered return is multi-affine. Correlated external randomness only mixes deterministic choices. The descending side with individual choices can also be computed by backward substitution, taking $\max(u,v)$ at ties. For deterministic ties either convention gives the same supremum, since the two choices are limits from the corresponding sides by dominated convergence. At zero use the limit from above, which skips zeros and is weakly better.

To prove (7), the best score order earns the largest score among independent successes, with zero for no success, in expectation. Its tail integral is $G$. Maximizing over orders and thresholds commutes, including when a supremum is approached only in the limit. Every positive cut reduces to 1 by rescaling the list. A zero cut is covered by limits. This proves both directions. Equivalently the test asks if the gain from rearranging scores at one cut ever exceeds the improvement obtainable by moving the cut in descending order. Unlike (5), this test tolerates local inversions. One can restrict it to lists with such an inversion.

The test is **countable** even for arbitrary atomic laws. Let $D$ be the multiplicative group generated by the positive rationals and all positive atoms of $X$. Use just $c_i\in D$, and in $L$ just $u\in D$ and rational choices for any free coin probabilities (also in testing the left side). For a fixed such list this gives the full supremum, by approximation at non-atoms and exact inclusion of all atomic cuts. For the list reduction, suppose there is a strict violation at cut 1. Group scales whose ratio belongs to $D$. Keep the class $D$ fixed and approximate each other class by multiplying its representative and all its members by the same factor tending to 1, with new representative in $D$. The order is preserved eventually. All ties at 1 are preserved, so the competing value converges. For the descending supremum take a subsequence realizing the upper limit, with near-optimal thresholds converging in $[0,\infty]$ and tie probabilities converging. At a positive finite limiting threshold, all indices with limiting ties belong to one class. Their tied values move together and along a further subsequence are all above, below, or at the moving cut. The resulting limit is a permitted return or a one-sided limit of such returns. A cut tending to infinity gives zero, and at zero the limit is bounded by the skip-zero rule. These limit statements follow by domination by a fixed multiple of $\sum_i X_i$. Hence the strict violation persists. In particular for non-atomic laws only rational probes are needed.

### Optimizing can remove a fixed-cut inversion

Let $e=1/1000$. From a uniform draw on $[0,1]$ move the whole interval $[e,2e]$ to $e$. Then $\mu=(1-e^2)/2>49/100$. The interior atom defeats (5), yet descending order wins for **all** optimized threshold versions.

For $0<z<1$ the rejection probability at normalized cut $z$ lies in $[z,2z]$ even at ties. For $z\ge2e$ the active conditional mean is $(1+z)/2$. With scales largest $a$ and second largest $b$, any strict score inversion at cut $u$ requires $u<5eb$. Indeed the larger member of the inverted pair must have normalized cut below $2e$, hence score divided by $u$ at least $\mu/(2e)$, while a cut at least $5e$ gives ratio at most $1/(5e)$. Inactive smaller scales cause no inversions.

At such a low cut, take any optimal score ordering for the specified coins. Its first two scales $c,d$ satisfy $c\ge\mu a$ and $d\ge\mu b$, since conditioning above a cut raises the mean and scores are bounded by scales. Raise the cut to $w=b/20$ in that same order. A loss is possible only on rejection of the first observation at the new cut and is at most $w$ there. On a newly rejected first observation we can also credit the full new second-observation contribution, of expectation at least $d\mu-w$. More explicitly, on that event the old return is at most $w$ and the new return is at least the second observation times its acceptance indicator. On the rest of the rejection event, any old return strictly above $w$ is preserved, using weak acceptance at $w$ (or a limiting cut). Independence gives an improvement at least
$$ (w-2u)(d\mu-w)/c - 2w^2/c > 0,$$
since $(1/20-1/100)((49/100)^2-1/20)>2/400$. There is no inversion at $w$, so the descending value there is at least as large. This proves strict inclusion of the fixed-cut class in the optimized class.

### Finite support and small witnesses

**Exact horizon test.** For a nonzero finite law, let $l$ be its smallest positive level and $z=P(X=0)$. Set $U_j=\mu(1-z^j)/(1-z)$, the value of taking the first positive outcome in $j$ unit draws. At a specified length $n\ge2$, descending is optimal for every list under each optimized tie convention if and only if
$$                            U_{n-1}\le l.                  \tag{8}$$
In particular the all-length class is exactly the laws with at most one strictly positive level, since $U_j\uparrow E[X\mid X>0]$. The sufficiency proof of (8) also works for infinite laws bounded away from zero on the positive event.

For sufficiency, the descending first-positive rule even beats every other order's DP. Write $A(L)=\mu\sum_i z^{i-1}L_i$ for this rule on a list. Suppose a competitor on the sorted multiset $L=(P,c,R)$ starts with $c$. Its continuation is at most $A(P,R)$ by induction since $U_j$ is nondecreasing. We can skip all zeros. An action with rejection probability $q\ge z$ and unscaled accepted first moment $w$ has $w\le\mu-(q-z)l$. With $j=|P|+|R|$,
$$ A(P,c,R)-qA(P,R)-wc\ \ge\ c(U_{j+1}-qU_j-w)\ \ge0.$$
The first inequality follows by replacing all scales other than $c$ by $c$. Each prefix coefficient in this difference is $\mu(1-q)$ times a nonnegative power of $z$, and each suffix coefficient is $\mu(z-q)$ times such a power. The second uses $U_{j+1}=\mu+zU_j$ and (8). This proves the induction, with the empty value zero. Taking every positive outcome is feasible at a common low threshold.

For necessity suppose $U_{n-1}>l$. Take **distinct** scales tending to 1, sufficiently close that the bands of scaled values of different positive atoms are disjoint. In descending order, for any cut, at most one band can be split, and the copies accepting that level form a prefix, up to a single randomized tie. Upper-bound zero ties by skipping. There are only finitely many deterministic patterns, and each has a continuous value for that pattern as the scales approach 1.

At the unit limit let $B_i$ denote the value when the first $i$ copies also accept a level $t$ of mass $p$, and all copies accept strictly above $t$. Let $V_j$ be the $j$-copy value of accepting strictly above $t$. If $z_t=P(X<t)$ then
$$ B_{i+1}-B_i=z_t^i p(t-V_{n-1-i}). $$
Since $V_j$ is nondecreasing, these increments can only switch from nonpositive to nonnegative. Thus every prefix is bounded by the better endpoint. In particular the descending upper limit is at most the best unit value of taking a common upper set of positive levels.

If that best set takes all positives, use the smallest scale first and drop just its $l$ level. The limiting gain is $P(X=l)(U_{n-1}-l)>0$. Otherwise take a best nonempty upper set, put the largest scale last and add just the next lower positive level $t$ there. The limiting gain is $P(X\le t)^{n-1}P(X=t)t>0$. Both patterns are feasible by cutting strictly between the relevant distinct scaled values. Either strict gap persists for sufficiently near-unit scales, proving (8). This argument covers independent, common and individually optimized tie decisions.

For the masses $(4,3,1)/8$ above, $U_1=3/4<1<U_2=9/8$. Descending on two items attains its DP bound by accepting every positive outcome at a common low cut. For three items, $a=101/100$ gives
$$ V_{ST}(a,a,1)=1059/800 < 8763/6400 \le V_{ST}(1,a,a). $$
Below $a$ both large copies accept all positives. At or above $a$ the unit copy contributes at most $3/8$, and even the first two DP steps on this continuation give at most $1059/800$. The competitor uses $201/200$. This separates two from three for every optimized tie version.

For an example with DP optimal at **every** horizon, put equal mass at 1 and 3. The two-level DP criterion holds. But $V_{ST}(a,1)=453/200 < 251/100\le V_{ST}(1,a)$ with the same $a$ and competitor cut. Below $a$ the first observation is always accepted. At or above $a$ the second contributes at most $3/2$. The upper bound follows even allowing the first step to optimize by DP there. Accepting just the two top levels (one per scale) attains it. The Pareto example below reverses this separation. Thus DP and each of the threshold notions are incomparable.

## 3. Continuous families

| Base law | DP | Fixed and optimized thresholds |
| --- | --- | --- |
| Gamma, any shape $>0$ (including Erlang) | yes | yes |
| Weibull, any shape $>0$ | yes | yes |
| Power distribution $P(X\le x)=x^k$ on $[0,1]$, $k>0$ | yes | yes |
| Pareto I, $P(X>x)=x^{-\alpha}$ on $[1,\infty)$, $\alpha>1$ | no, already at two | yes |

Arbitrary positive rescaling is implicit. For Pareto the threshold conditional mean is $\mu\max(1,t)$, $\mu=\alpha/(\alpha-1)$. At $r\ge\mu$ the left side of (2) vanishes while the right side is positive. For instance $\alpha=r=2$ gives $4$ versus $17/4$.

For the power distribution, $F(t)=(k+t^{k+1})/(k+1)$ up to 1 and $F(t)=t$ thereafter. If $F_r(v)\ge1$ the swap advantage is nonnegative by monotonicity. Otherwise $v<1$, and differentiating the advantage with respect to $v$ gives
$$ (v/r)^k\left(F(v)^k-F_r(v)^k\right)\le0.$$
Thus it is nonnegative by comparing to the first subsequent point where $F_r(v)=1$, which exists by continuity and $F_r(1)\ge1$.

For all the continuous positive-density examples the fixed-threshold result also follows by the following direct comparison. On $z\ge1$ the conditional density of $X/t$ given $X>t$ is proportional to $t f(tz)$. For increasing $t$ the ratio of new density to old is nonincreasing in $z$ on the common support for gamma, Weibull and power. Indeed for $f(x)\propto x^{k-1}\exp(-x^p)$ it is a constant times $\exp(-(t_2^p-t_1^p)z^p)$ for $t_2>t_1$. For power the ratio is constant until the new support ends. After normalization, the density difference therefore changes sign at most once, from positive to negative. Subtracting the crossing location from $z$ before integrating the difference proves that the mean cannot increase. This gives (5).

### DP proof for gamma and Weibull

In fact take
$$ f(x)=A x^{k-1}\exp(-x^p),\qquad x>0,\quad k,p>0,\quad p\le k+1,$$
where $A$ normalizes the integral. Gamma uses $p=1$ and Weibull $k=p$. All moments needed below exist. We give the calculus details because the fixed-threshold property on its own would be insufficient.

Write $C=P(X\le x)$, $M=E[X;X>x]$, both viewed as functions of $x$. Then
$$ F=xC+M,\quad F'=C,\quad M'=-xf,\quad
 h=xf/C,\quad H=x^2 f/M,\quad K=1+h+H.$$
We will use strict quasiconvexity of $K$ to rule out a bad interior minimum.

**Shape.** In coordinate $y=x^p$, $h$ is decreasing and convex and $H$ is increasing and convex. Indeed with $\alpha=k/p$, $\beta=(k+1)/p$,
$$
 h=\frac{p}{\int_0^1(1-z)^{\alpha-1}e^{yz}\,dz},\qquad
 H=\frac{p}{\int_0^\infty(1+z)^{\beta-1}e^{-yz}\,dz}.
$$
These formulas follow by substituting $(u/x)^p=1\mp z$ in the tail integrals. Differentiate under the integral, justified locally by exponential decay on the infinite interval and integrability on the bounded one. For either denominator $I$, reciprocal convexity is $I I''\le 2(I')^2$, or $E Z^2\le 2(E Z)^2$ under the normalized integrand. For $\alpha<1$ the first integrand is increasing, so $EZ\ge1/2$ by reflection and $EZ^2\le EZ$. In all other cases the relevant integrand is log-concave since $\beta\ge1$. For clarity, a log-concave density $g$ here has survival $U$ satisfying $U(s+t)\le U(s)U(t)$. The ratio $g(s+z)/g(z)$ is nonincreasing, taken as zero past the support. Integrating against $g$ over $z\ge t$ gives at most its full mean $U(s)$ times $U(t)$, by the same single-crossing comparison. Integrating the inequality over $s,t\ge0$ yields $EZ^2/2\le(EZ)^2$. In particular $K$ is convex in $y$.

In fact $K$ is **strictly** convex in $y$. For $h$ the bounded-support moment bound is strict. In the log-concave case $U(s+t)=0<U(s)U(t)$ on a set of positive area, and in the increasing case $Z^2<Z$ almost surely.

**The boundary $v=0$.** Let $g(z)=\mu e^z f(\mu e^z)$, the density of $\log(X/\mu)$, and set $b(z)=g(z)-e^{-z}g(-z)$ for $z>0$. Mean balance gives $\int_0^\infty(e^z-1)b(z)\,dz=0$. The log ratio of the two terms of $b$ is
$$ (2k+1)z-\mu^p(e^{pz}-e^{-pz}),$$
strictly concave on the positive ray, zero at 0 and eventually negative. Thus $b$ changes sign from positive to negative at some $z_0>0$. For $r\ge1$, $(e^z-r)_+/(e^z-1)$ is nondecreasing in $z>0$. Replacing this ratio by its value at $z_0$ can only increase its integral against $(e^z-1)b(z)$. Therefore
$$ E(X-r\mu)_+ - r E(\mu/r-X)_+
   =\mu \int_0^\infty (e^z-r)_+ b(z)\,dz \le0. $$
This proves (2).

**A structural extension of the two-item test.** For any continuous strictly positive density on $(0,\infty)$ with finite mean, (2) suffices if $K$ is strictly quasiconvex, meaning its value between any two distinct arguments is strictly less than the larger endpoint value. The shape calculation establishes this for our families.

To prove it, normalize the scales to $1,b$, $0\le b\le1$, taking $F_0$ to be the identity. Minimize the log ratio of the descending to reversed values, $\log F(F_b(v))-\log F_b(F(v))$. It is continuous by the Lipschitz bound on the maximum, both values are at least $\mu$, and the ratio tends to 1 uniformly as $v\to\infty$ since both values lie between $v$ and $v+2\mu$. At $b=0,1$ the log ratio vanishes. At $v=0$ it is nonnegative by (2). Hence any negative value would yield a negative interior minimum by restriction to a large compact rectangle.

Use coordinates $x=\log v$, $y=\log(v/b)$, so $x<y$. Put
$$ L(u)=\log(F(e^u)/e^u),\quad A(u)=e^u C(e^u)/F(e^u),
\quad B(u)=1-A(u),\quad k(u)=K(e^u). $$
Here $0<A,B<1$, $L>0$, $L'=-B$ and $A'=kAB$, since $(\log(A/B))'=k$. With subscripts denoting evaluation, put $s=x+L(y)$ and $t=y+L(x)$. The log ratio becomes
$$ P(x,y)=L(y)+L(s)-L(x)-L(t). $$
At a stationary point $P_x=B_x A_t-B_s=0$ and $P_y=B_t-B_y A_s=0$. In particular, writing $q=B_x B_y$, we have
$$ B_s=B_x A_t,\quad B_t=B_y A_s,\quad A_x=(1-q)A_s,\quad A_y=(1-q)A_t. \tag{9} $$

We first prove $k_x>k_s$ and $k_t>k_y$. Set $Z(u)=u+L(x)+L(y)-L(u)$ on $[x,y]$, an increasing map from $[x,y]$ onto $[s,t]$ with $Z(u)>u$. Write $W=\log(A/B)$. By (9) the function
$$ W(Z(u))-W(u)-\log A(u) $$
has equal endpoint values $-\log A_x-\log A_y$. Its derivative is $(1+B_u)(k(Z(u))-k(u))$. Rolle's theorem gives $x<u<y$ with $k(u)=k(Z(u))$. By strict quasiconvexity, $k_x>k(u)$ and $k_t>k(Z(u))$. Applying it again on $[x,Z(u)]$ and $[u,t]$, respectively, gives the claimed strict comparisons since $x<s<Z(u)$ and $u<y<t$.

Finally let $D=k_s-k_t$. Differentiating once more and substituting (9) gives
$$
\begin{aligned}
 P_{xx}&=B_s[-A_x(k_x-k_s)+B_x B_t D],\\
 P_{yy}&=B_t[-A_y(k_t-k_y)+B_y B_s D],\\
 P_{xy}&=-B_s B_t D.
\end{aligned}                                                \tag{10}
$$
If $D\le0$, then $P_{xx}<0$. If $D>0$ the second derivative in direction $(1,1)$ is strictly less than $B_s B_t(B_x+B_y-2)D<0$. Neither is possible at a local minimum. This proves the extension, and hence the gamma and Weibull results.

## Verification and scope

Run `python3 scripts/verify.py` and invoke Lean 4 + Mathlib (`lean`) on each of the six files under `lean/`. Every lemma and theorem has been verified with zero `sorry` and strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| File | Formal coverage |
| --- | --- |
| `Order.lean` | Sorting by interchanges, realization of continuations, the integral DP operator on a probability space and its exact test, the affine threshold rule, fixed-score ordering, and the integral envelope criterion |
| `Examples.lean` | Universal two-scale comparisons, the strict three-item counterexamples, the two-positive-level sufficient condition, and the DP versus threshold witness with uniform mass on two points. Threshold bounds allow an arbitrary tie decision at each position |
| `Finite.lean` | Finite linear-program reduction, active line inequalities, induction for the horizon bound, prefix and perturbation inequalities, and tie interpolation |
| `Smooth.lean` | The two-variable interior minimum proof, including Rolle's theorem, directional second derivatives and the compactness reduction under the stated shape and boundary hypotheses |
| `Calculus.lean` | Log-coordinate differentiation, paired tail and crossing identities, the differentiable log-concavity test, power derivative comparison and Pareto formulas |
| `Shape.lean` | Moment and reciprocal convexity inequalities and integration of single-crossing comparisons |

The formalization starts at the reward recurrences specified in the problem. It proves the central tests and checks the discrete counterexamples. Some steps are supplied as mathematical proofs in this document, including the countable approximation with ties, passage from perturbed scales to unit limits, and the integration and change-of-variable arguments that verify the analytic hypotheses for particular densities. The files do not constitute an end-to-end formal construction of every probability law. The SymPy checks are symbolic identities. The Fraction checks independently evaluate the displayed witnesses, threshold decisions at the atoms, 33 finite-law polyhedral comparisons and 165 finite-horizon comparisons. These finite checks supplement the universal proofs.
