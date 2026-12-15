# Infinite accumulation for the BMO5 return map

**Every infinite return trajectory has infinitely many normalized accumulation points in $[0,1]$. Its level increments are not eventually periodic.** The arguments cover every positive integer period.

These are implications about arbitrary trajectories. The normalized blank runs are pairwise disjoint. **For each machine, this work leaves open whether it halts or runs forever on a blank tape.**

## Map and statements

Use the shifted counter $x=n+1$ and set

$$
A_k=5\cdot 2^k,\qquad H_k=A_k-k-5,\qquad x=H_k+v,\qquad z=v/A_k.
$$

The endpoints $H_k$ are fatal: they have no successor. Between consecutive endpoints, $1\le v\le A_k-2$ and the next counter is $A_k+3v-3$. In particular $H_0=0$ and there is no subtraction below zero. In the unshifted coordinate this gives $n'=3n-10\cdot 2^k+3k+14$ on $H_k<n+1<H_{k+1}$.

[Challenge.lean](Challenge.lean) gives the statements in standard Mathlib vocabulary. [Solution.lean](Solution.lean) proves them without importing the challenge. The declarations below are in namespace `BMO5`.

| Theorem | Conclusion |
|---|---|
| `infinite_accumulation` | Infinitely many subsequential limits (`MapClusterPt`), and infinitely many accumulation points of the **set** of values (`AccPt`, with the point itself removed). |
| `aperiodic` | For every start index $N$ and period $p>0$, some $i\ge N$ has $d_{i+p}\ne d_i$, where $d_i=k_{i+1}-k_i$. |
| `no_periodic_shadow` | No positive-gain binary block closes in both real coordinates below while satisfying the two integer endpoint observations. |
| `fatal_progressions` | For any $0\le l<u\le1$ and prescribed residues of $k,v$ modulo any $M>0$, there are fatal preimages with $l<z<u$ along a whole arithmetic progression of levels. Its first level can exceed any bound. Return depth and level gain are positive and constant along the progression. |
| `noChartTrap` | Suppose every member of $S$ has a successor in $S$. If membership at high levels is locally determined by the residues of $k,A_k,v$ away from finitely many real cuts, then $S$ is empty. The modulus and cutoff may vary locally. |
| `counter_separation` | The unshifted return orbits starting at $4,1,10$ share no value pairwise, including possible endpoints. |
| `blank_dynamics` | The three literal machines have no common normalized configuration pairwise at **any two independent times**. For each machine, avoiding F0 is equivalent to existence of an infinite trajectory from its specified shifted counter. |

## Proof of the limit theorem

### A bounded correction before taking limits

Write $k=k_i$, $j=k_{i+1}$. The counter increases, the levels tend to infinity, and $0\le d_i\le2$. One must not assume the increments are binary: the shifted return $70\to151$ goes from level 3 to level 5. The update is

$$
v_{i+1}+A_j=3v_i+j+2+A_k.
$$

Since $x_{i+1}\le 2x_i+2k_i+5$ and $j\le k+2$, the quantity $X_i=x_i+2k_i+9$ at most doubles. Thus $A_{k_{i+t}}\le X_i2^t$ for every $t$. See [Dynamics](BMO5/Dynamics.lean).

For the **actual** increments, including possible twos, put

$$
\alpha_i=\sum_{t\ge0}\frac{d_{i+t}}{3^{t+1}},\qquad
b_i=\frac{k_i+2+3\alpha_i}{2},\qquad
r_i=\frac{v_i+b_i}{A_{k_i}}.
$$

Then $0\le\alpha_i\le1$, $0<r_i\le2$, and $r_i-z_i\to0$. In particular $r_i\le1$ is **not** assumed. Direct substitution gives

$$
3\alpha_i=d_i+\alpha_{i+1},\qquad
2^{d_i}r_{i+1}=3r_i+1-2^{d_i}.
$$

The error $e_i=v_i-A_{k_i}r_i=-b_i$ is strictly negative. Equivalently $b_i=\sum_{t\ge1}(k_{i+t}+2)/3^t$: telescope $3b_i=b_{i+1}+k_{i+1}+2$ and bound the discarded term by $X_i(2/3)^t$. For two bounded solutions of the second recurrence, the difference multiplied by the current scale grows by a factor of three at every step. The scale bound forces equality on any tail. See [Correction](BMO5/Correction.lean), in particular `debt_series`, `unique` and `branch`.

### Why a finite limit set would force periodicity

Choose a nearest limit point $s_i$ to $z_i$. If infinitely many terms stayed a positive distance from the limit set, compactness would supply a limit point in the closed region so excluded. Thus $r_i-s_i\to0$. On each fixed triple $(s_i,s_{i+1},d_i)$ the residual of the second recurrence is constant and tends to zero along occurrences. With finitely many triples it vanishes eventually. Uniqueness gives $r_i=s_i$ on that tail.

Now both consecutive slopes lie in $(0,1]$. A jump by two would give $4r_{i+1}=3r_i-3\le0$. The digit is 0 for $3r_i\le1$ and 1 otherwise: **at equality a rise would give zero**. Equal slopes therefore force equal digits and equal successors. A repeated member of this finite set forces a periodic itinerary. This is [Limit](BMO5/Limit.lean).

For the punctured version, a temporal cluster point $x$ isolated in the range must be visited exactly infinitely often. Some digit $d$ recurs at these visits. Their successors approach $(3x+1-2^d)/2^d$ strictly from above, since the extra term is $(k_{i+1}+2)/A_{k_{i+1}}>0$ and tends to zero. Each such new accumulation point has at most three possible antecedents. See [Distinct](BMO5/Distinct.lean).

### Excluding every positive period

Suppose the digits repeat with period $p>0$ on a tail. The series gives periodic $\alpha$; translating $r$ by $p$ gives another bounded solution, hence the same $r$. Each recurring slope is at most one by $r_i-z_i\to0$, so the digits on the tail are binary by the preceding argument. Since levels escape, one block has positive gain $q$. No minimality or preassigned relation between $p$ and $q$ is needed. See [Aperiodic](BMO5/Aperiodic.lean).

For a block $d_0,\ldots,d_{p-1}$ put $Q_i=\sum_{j<i}d_j$. Expanding the two recurrences yields

$$
(3^p-1)\alpha=\sum_{i<p}3^{p-1-i}d_i,\qquad
(3^p-2^q)r=\sum_{i<p}3^{p-1-i}2^{Q_i}d_i.
$$

Set $D=2^q-1$. Subtract $2v+k+2+3\alpha=10\cdot 2^k r$ between successive visits. This makes $2^{k+1}(5Dr)=2(v'-v)+q$ integral. The second denominator is odd, so $R=5Dr$ is integral and **then** $q$ is even. Multiplying the first observation by $D$ makes $3D\alpha$ integral. The first denominator is prime to three, so $S=D\alpha$ is integral. Writing $k=j+q\ell$ leaves $2^k-2^j$ divisible by $D$ and $k-j$ even. Hence $2\cdot2^jR-3S-jD$ is an even multiple of $D$. These cancellations and the wrap are in [Gates](BMO5/Gates.lean).

[Rotation](BMO5/Rotation.lean) proves the resulting integer system impossible for **every** word. It first removes powers of three from the working scale and both coordinates; cancelling the original $D$ modulo three would be invalid. Carry the parity relation forward from level $j$ through the rise that reaches $q$. Subtracting $10Dr$ there leaves an even $W=10r-3\alpha$ in $[-3/2,10]$. Going backwards at relative level $-h$, use $W=10r-3\cdot2^h\alpha$. A stay requires residue 0 modulo three; a rise requires residue 1 and gives

$$
W_{\rm prev}=(2W+10-3\cdot2^{h+1})/3.
$$

The known rise leaves only 4 or 10. The latter forces $\alpha=0$, inconsistent with a positive-weight cycle. Starting at 4 forces **4, then 2**, and 2 has neither predecessor. Cyclic closure supplies the needed history even for short blocks. This contradicts periodicity and completes both limit arguments.

## Fatal points and charts

For a word of stays and rises ending in a rise to a fatal point, the exact equation is $Dv+B(k)=A_k C$, now with $D=3^{\text{length}}$. The debt $B$ has slope $(D-1)/2$. A scale bound ensures the equation realizes an actual path inside the required open intervals ([Charts](BMO5/Charts.lean)). Ternary lifting adjusts the level while preserving old congruences. For the cofactor prime to three, adjacent swaps at two successive levels give shifts with $2\cdot9\delta(k)-9\delta(k+1)=27$, a unit. Repeated padded segments fix the weights of these switches. Finally the inverse branches $z/3$ and $(1+2z)/3$ steer a prefix into any desired open cell. See [Control](BMO5/Control.lean) and [Universal](BMO5/Universal.lean).

If a nonempty set has an outgoing edge back into itself at each point, it supplies an infinite trajectory. Choose a limit point outside the cuts and the endpoints. A sufficiently late visit forces membership of a fatal preimage in the same neighbourhood with the same labels; refine the modulus by an eventual period of $A_k\bmod M$ to match the scale label too. Determinism and the lack of any edge from the endpoint contradict closure. This also allows arbitrary behaviour in strips of vanishing width at finitely many cuts. It does not rule out all nonuniform invariants or imply that a given orbit meets any particular cell. See [Obstacles](BMO5/Obstacles.lean).

## Blank starts and comparison conventions

| Machine | Renaming to the 167198 table | Reflection | First shifted counter | Unshifted comparison start |
|---|---|---|---:|---:|
| 50372 | A → B → C → A | no | 1 | 4 |
| 87254 | A ↔ D | yes | 2 | 1 |
| 167198 | identity | no | 3 | 10 |

In the common orientation the observation for $x$ has state D, a blank left half and the word `10` followed by $2x$ ones, with the head on the initial `1`. [The three initial sweeps](BMO5/Machine.lean) reach this form after 6, 11 and 21 transitions, respectively. At level zero the return is $x'=3x+2$, so the first returns are $1\to5$, $2\to8$ and $3\to11$. The comparison takes $n=x-1$ after one return for 50372 and 167198 and at the initial observation for 87254. This gives $5-1=4$, $2-1=1$ and $11-1=10$ in table order. The source reductions can sample the same counter at different machine times.

[Forest](BMO5/Forest.lean) proves injectivity, including when two level ranges overlap, by the alternating nonzero residues of $A_k$ modulo three. The distinct roots $1,2,3$ have no predecessors.

[Interface](BMO5/Interface.lean) checks the literal transition tables on tapes indexed by the integers relative to the head. Reflection fixes the head. F reading zero is absorbing **without erasing the tape**. Symbolic sweeps prove the first return or stop with no skipped observation. Equal intermediate configurations would give the same next observation, and even a stopped tape retains the fatal index. The disjoint roots exclude this. Equality compares the state and every tape bit, including implicit blanks, not list lengths or absolute head positions. [Returns](BMO5/Returns.lean) relates avoidance of F0 to infinite returns, without choosing either outcome.

## Verification

Lean 4.36.0; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0). From the root of a checkout:

```sh
lake exe cache get
lake --wfail build
lake env lean scripts/Audit.lean
lake env leanchecker -v Solution
lake env leanchecker --fresh -v Solution
lake comparator
scripts/verify-comparator.sh
lake comparator --paranoid
```

`Audit.lean` checks all project proof modules, including private declarations, against `propext`, `Classical.choice`, `Quot.sound`. The seven intentional statement placeholders occur only in `Challenge.lean`. The shell script adds the bundled NanoDa and con-ron checkers using a temporary configuration; `--paranoid` also runs Lean paranoid, lean4lean and con-leche. On a trusted local checkout without bubblewrap, the Comparator commands and the shell script accept `--inadvisably-no-sandbox`; this disables isolation and does not constitute a hosted verification.

For negative controls, run `python3 scripts/negative.py` in an **idle disposable checkout**. It temporarily mutates the challenge, requires nine statement mismatches after successful builds, restores the bytes and checks the original. It accepts the same optional sandbox flag.

## Sources

The [bbchallenge wiki, revision 8415](https://wiki.bbchallenge.org/w/index.php?oldid=8415) records the family and analyses by mxdys and dyuan01. The [busy-beaver-explorer comparison](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/ae69d7a8e4a73891137e777f678d8f76f93c2da2/tools/number-theory/samemap.py) gives the common closed form and finite orbit comparison. The adjacent-swap method and the two-level identity are indebted to [the all-moduli obstruction](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/538). The actual fatal paths above enforce the level inequalities. Further credits and the scope of the literature check are in [formalization.yaml](formalization.yaml).
