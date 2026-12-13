# Proof audit A: Sections 1.1–3 and Theorem 1, 13 December 2026

Process-separated AI review (frontier tier), cold: given the paper and its cited sources, no earlier verdicts. Read-only on candidate commit 1670471. Condensed from the auditor's report.

**Verdict: no gap or error found in scope.** The full statement of Theorem 1 survives: the design group, the multipliers, $\mathcal A(H)\cong C_2\times\mathrm{Aut}(\Delta)$, and the order $abqr(q-1)(r-1)$.

| Result | Verdict | Notes |
| --- | --- | --- |
| §1.1 definitions | VERIFIED | Parameters, $BB^{\mathsf T}=4tI-J$, $\lvert D\rvert =2t-1$, multiplier convention |
| Theorem 1 statement | VERIFIED | Order equals Ó Catháin–Stafford Conjecture 1 (read in the manuscript); multipliers equal the stabilizer of $(0,0)$ |
| Lemma 3 | VERIFIED | Column border via the negation relabelling; common sign; citation slightly off target (see below) |
| Lemma 4 | VERIFIED | Kantor (1985) applied within hypotheses; only the projective case remains; Sylvester step correct |
| Ito's list (Ó Catháin 2012, Theorem 10) | VERIFIED | Paraphrase accurate |
| Lemma 5 | VERIFIED | $\mathbb F_2[T]$ is a field, $T=K^\times$, normalizer action through Galois |
| Theorem 1 proof | VERIFIED | Affine and non-affine border cases (no element of order 35 in GL(6,2)); orbit partitions; one invariant partition suffices, so the full group is determined; intersection table recomputed; restricted inner products; character constant; Lenstra Theorem 1 applies exactly |
| Signed group for twins | VERIFIED | Follows from Lemma 3 once the row group is intransitive |
| Lemma 6 | VERIFIED | Kernel a 2-group, Sylow correction, affine form in a prime field |
| Proposition 7 | VERIFIED | Affine, non-affine and intransitive cases; Müller Proposition 1 applied as stated |
| §7.1 versus $q>3$ | CONSISTENT | The hypothesis is used exactly at the affine border step and $s,m\ge5$ |

Citation notes: line 130 cites [OCS, Lemma 11], whose statement is the cocyclic case; Lemma 8 of that paper (or Ó Catháin 2012, Theorem 16) is the direct reference. Line 216: Lenstra attributes Theorem 1 to McConnel, Carlitz being the case $\lvert E\rvert =2$. Line 173 wording ("adjacent points along the two axes") could say "along lines parallel to the axes".

Sources read: Kantor 1985; Lenstra 1990 Theorems 1–3; Müller math/0310200 Proposition 1; Ó Catháin 2012 DCU copy (Theorems 10, 16, 21, 23, Corollary 24); Ó Catháin–Stafford manuscript (Lemma 11, Theorem 13, Conjecture 1).

Exact checks (pynauty, one core): design and signed orders at (5,7), (7,9), (9,11), (11,13) and (3,5) match; design orders at (25,27) = 1263600 and (27,29) = 855036 match Theorem 1; for each nonexceptional case every generator preserves both coordinate partitions, at (3,5) neither. A signed computation at (25,27) was stopped at 120 s to respect the CPU cap.

Not in scope: Theorem 2, Sections 4–6, 7.2–7.4.
