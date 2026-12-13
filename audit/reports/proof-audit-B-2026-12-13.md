# Proof audit B: Theorems 2, 8, 9, Corollaries 10, 11, Section 7.3, 13 December 2026

Process-separated AI review (frontier tier), cold: given the paper and its cited sources, no earlier verdicts. Read-only on candidate commit 1670471. Condensed from the auditor's report.

**Verdict: no gap or error found in scope.** The narrowest surviving statements are the statements as printed.

| Result | Verdict | Notes |
| --- | --- | --- |
| Problem 38 claim | VERIFIED | Bugeaud–Mignotte–Siksek Theorem 1 has no coprimality condition and covers composite exponents; row $D=27$ is $(0,3,3)$; the factorization for $\alpha=2$ gives $p=14$ or $6$. Günther p. 70 footnote 4 and Theorem 3.5.8 match; checked at $p=31,43,127,223,283,811$ |
| Theorem 2 (with Lemma 6, Proposition 7) | VERIFIED | $\mathrm{Mult}(D)=U$; kernel a 2-group, Sylow correction; affine, non-affine and intransitive cases; Müller Proposition 1 as stated; the case $p+1=2^e$ occurs ($p=127$, $131071$) and is handled |
| Theorem 8 and the centering procedure | VERIFIED | $p$ divides $\lvert \mathcal A(H')\rvert$ exactly once, so both translation groups are Sylow even when the equivalence moves the border; uniform at $p=3,7,11$; non-affine case by Ó Catháin 2012 Corollary 24; affine case by Moorhouse Theorem 1.2 (only Sylvester survives for $2^e$, $e$ odd); worked example recomputed |
| Theorem 9 and Section 6.1 | VERIFIED (given Theorems 1, 2) | Development from a regular subgroup; border matching for signed equivalence; Hall Sylow normal; abelian uniqueness via fixed-point counts; necessity and constructions of both nonabelian types; gcd table checked at six pairs |
| Corollary 10 | VERIFIED | In any regular embedding the image of $P$ is a Sylow subgroup acting faithfully on $\mathbb F_{p^{2t}}$, so element orders divide $p^{1+\nu_p(t)}<p^t$; DPSS Theorems 4.6, 5.3 and the seven example groups read |
| Corollary 11 and Section 7.2 | VERIFIED | Every parameter coincidence covered; matches Ó Catháin 2013 Theorem 45 and the p. 18 question |
| Section 7.3 | VERIFIED | Second Multiplier Theorem hypotheses hold; Theorem 37 applies; Paley order from Ó Catháin 2012 Theorem 21; independent enumeration reproduces 80 sets, six classes, multiplier counts and all group orders, and entries 16, 17, 20 |

Notes: (a) Theorem 8's affine case depends on Moorhouse's unpublished preprint; (b) the restatement of Problem 39 silently corrects $\mathbb F_p$ to $\mathbb F_q$; (c) the letters $L$, $e$, $d$ are reused with different meanings in different sections (cosmetic); (d) no mis-citations among the items checked.

Sources read: Bugeaud–Mignotte–Siksek, Ó Catháin 2013, Ó Catháin 2012 DCU copy, Müller, Moorhouse (Theorem 1.2, Section 5), Gordon–Schmidt, DPSS, Günther. Not read: Pálfy (background only), Kantor (other auditor's scope). Computation: about 8 CPU-seconds, independent of the repository scripts.

Dispositions: (a) the paper now marks Moorhouse as an unpublished preprint where it is used and the README states the dependency; (b) the restatement now says the source writes $\mathbb F_p$; (c) left as is.
