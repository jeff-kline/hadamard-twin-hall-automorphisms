# Cold audit of the twin recognition proof, 13 December 2026

Process-separated frontier-tier examiner, two stages. Stage 1 saw only the statement; its findings were sealed before stage 2 (SHA-256 `5cdf5163e7dd560180d9fa6e609698bddd889e2e2861a7a46432971ac41135fa`, re-verified by the root agent). Stage 2 audited the three-page proof `reviews/twin-recognition-2026-12-13/twin-recognition.tex`, which became Section 2 of the paper. About 50 CPU-seconds on one core.

Verdict: PROVED as written. Every bound in the exclusion argument was re-derived by hand; the elementary argument needs $s\ge14$ exactly (the unbalanced bound fails at $s=12$). Computations of signed groups for $s=4,6,8,10,12,14$ (Paley inputs, and a doubly regular tournament of order 15 at $s=14$) and of all marked quadruples at $s\le14$ found no counterexample; at $s=14$ the largest non-grid value is 124 against the threshold 140. For Paley inputs $H(A,C)$ equals the twin prime power matrix entrywise. Two optional wording suggestions (state the $2(s+1)$ bound on the unused region; state that equality at $s=14$ makes every component bound tight) were applied. Not checked by the examiner: uniqueness of the small inputs (since checked by `code/verify-small-inputs.py`), the Carlitz–McConnel statement, and the catalogue counts (since checked by `code/verify-784.py`).

## Stage 1 findings (sealed)

```text
STAGE 1 findings (statement-only attack), 2026-12-13. Written before reading the paper.

Setup: H(A,C) built exactly as stated; A,C checked: zero diag, zero row sums, MM^T=mI-J, symmetric iff m=1 mod 4,
skew iff m=3 mod 4; H H^T = s^2 I verified for s=4..14.
Inputs: Paley (GF(p) or GF(p^2) quadratic character) for q,r in {3,5,7,9,11,13}; DRT(15) from skew-normalising
the doubled skew Hadamard matrix [[H8,H8],[-H8^T,H8^T]] (H8 = Paley skew order 8) -- all 16 normalisation rows
gave one isomorphism class, Aut=21, no anti-automorphism (C not iso to -C).

COMPUTED (pynauty, 4n-vertex signed graph, rows/cols colored separately => no transposition):
 s  |Aut H(A,C)|   predicted 2(|Aut+A||Aut+C| + |Aut-A||Aut-C|)  border row/col orbit
 4  10321920       120                                          nontrivial  -> claim FALSE at s=4 (expected, excluded)
 6  840            840   (A +10/-10, C +21/-21)                  {0}
 8  6048           6048  (A +21/-21, C +72/-72)                  {0}
10  15840          15840 (A +72/-72, C +55/-55)                  {0}
12  17160          17160 (A +55/-55, C +78/-78)                  {0}
14  3276           3276  (A +78/-78, C +21/-0)                   {0}
So at s=6..14 the full signed automorphism group equals the grid group (the grid maps form a subgroup of that order),
border fixed. With uniqueness of inputs at s<=12 this gives the equivalence statement there (inferred:
phi o psi^-1 is an automorphism for any grid psi).
s=14 equivalence: H(A,C) ~ H(A,-C) found equivalent, as grid-predicted (eps=-1, A~-A). Did not obtain a second
DRT(15) class, so non-trivial inequivalence at s=14 not tested.

Quadruple invariant S(Q) = sum_col prod of 4 rows; |S| histogram tops (computed, all quadruples):
 s=6 : max 12 = s^2-4s; attained by 10710 quadruples incl. border and many non-line/non-rectangle types.
 s=8 : max 32 = s^2-4s; attained by 3150: rect 756 (all), lines 252, border 630, I[2,2]X[1,1,1,1] 1512.
 s=10: max 60; attained by 2178 = all 1980 rectangles + 198 line-x quadruples. Border none.
 s=12: max 96; attained by exactly the 4290 rectangles.
 s=14: max 140; attained by 8190 rectangles (all) + 546 line-i quadruples (DRT(15) blocks). next value 124.
=> marked-quadruple route (marked = |S| = s^2-4s) works at s=10,12,14 for these inputs; FAILS at s=6,8
(border and non-grid quadruples marked), so a threshold s>=some s0 is genuinely needed.
No counterexample to the claim found.
CPU used ~50 s.
```

## Stage 2 verdict

```text
STAGE 2 verdict (written before reading README/draft/checks): PROVED as written (s>=14 by hand, s=6..12 by
computation + cited classifications). No unsupported step found. Minor presentational notes only.
Stage-1 file SHA-256: 5cdf5163e7dd560180d9fa6e609698bddd889e2e2861a7a46432971ac41135fa
Hand checks: entry rule; rectangle S=+(s^2-4s); unbalanced 1+9(s+1) (needs s>=14: s^2-13s-10>0); border-triple
u(1+v), -v(1+u), (q-3)(r-3)+16=s^2-6s+24; 2+2 vs 1111: (m-2)(n-4)+6+4+8+1, corner pair (j,x1),(j,x2) cancels at
s=14 -> <=138; four-distinct (u-2d)(v-2e)+8(d+e)+41, f-f(0,0)=-14d-10e+4de<0 unless d=e=0 at s=14; tournament
on 4 vertices argument; Section 3 grid/sign/column-map/eps steps.
Computed: |Aut| 840/6048/15840/17160 (+3276 at s=14), H(A,C)==Paper-B matrix for s=6..12; testlocal.py
(exhaustive local relaxation): non-grid max 124 (s=14) and 176 (s=16), below 140, 192.
```
