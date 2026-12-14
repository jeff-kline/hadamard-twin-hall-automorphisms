# Lean statement review

The Lean kernel checks that the proofs in `lean/` are correct. It does not check that the formal statements say what the paper says. This record covers that question.

**Verdict: PASS WITH NOTES.** `TwinHad.recognition` states Theorem 1 exactly for even $s\ge14$ (EQUAL clause by clause, WEAKER only in scope: the paper covers $s\ge6$). `TwinHad.equiv_iff` states the equivalence criterion after Theorem 1 exactly for $s\ge14$.

## Process

1. The definitions and statements were written before any proof, with `sorry` bodies, on a `lean` branch of this repository (13 December 2026). The orchestrating agent (Claude Opus) wrote the proof route and read every statement against the paper.
2. A cold review by a process-separated Claude Opus agent compared every definition and statement with `paper/main.tex` (Section 1.1, Theorem 1, Section 2, Lemma 4) before reading the plan. It re-derived statements 1 to 7 and 10 by hand and ran a numeric mirror of the Lean definitions (about 1.5 CPU-seconds): at $s=4$, 6, 12 and 18 both factors are twin factors, $HH^{\mathsf T}=s^2I$, $H^{\mathsf T}=H(-A,C)$, $H(-A,-C)=H$ and the rectangle value is correct; at $s=18$, exhaustively up to translation, no marked quadruple contains the border and every marked quadruple of finite rows is a rectangle; at $s=4$ and 6 both claims fail, as the paper allows. Verdict PASS WITH NOTES, no required change.
3. The statements were then frozen and the proofs written by a Claude Sonnet prover in four rounds (11 CI runs, about 46 minutes). At each round the orchestrator checked that the statement text was unchanged, that no `sorry`, `admit`, `native_decide` or new axiom appeared, and read the axiom report from the CI log. [Round reports](../rounds/)
4. The equivalence criterion (`equiv_iff`) was added in the last round. A second cold review by a process-separated Claude Opus agent compared it, and the final `recognition`, with the paper. Verdict EQUAL for both.

## Statements

| Lean | Paper | Mark |
|---|---|---|
| `IsTwinFactor`, `core`, `twinH`, `SignedEquiv`, `rowProdSum`, `rookAdj` | Section 1.1; Section 2.1; Section 2.3 ("joined") | EQUAL (`rowProdSum` is defined for any set of rows; `rookAdj` is the paper's derived form of "joined") |
| `IsTwinPair` | twin pair of orders $s-1$ and $s+1$ | EQUAL for $s\ge1$ (`card I + 1 = s`); every use has $s\ge4$ or $s\ge14$ |
| `IsTwinFactor.mul_transpose` | $MM^{\mathsf T}=mI-J$ | EQUAL |
| `twinH_hadamard` | $H(A,C)$ is a Hadamard matrix of order $s^2$ | EQUAL (carries an unneeded `4 ≤ s`) |
| `twinH_neg_neg`, `twinH_transpose` | $H(-A,-C)=H(A,C)$; transposing | EQUAL; equivalent form |
| `recognition_converse`, `tripleEquiv` | converse in Theorem 1 | EQUAL |
| `SignedEquiv.symm`, `rowProdSum_equiv` | $\lvert S\rvert$ is invariant | EQUAL; `rowProdSum_equiv` is stronger (exact sign) |
| `rect_value` | $S=s^2-4s$ on rectangles | EQUAL |
| `border_not_marked`, `finite_marked` | Section 2.2, claim for $s\ge14$ | EQUAL |
| `rook_product_form` | Section 2.3, lines and their sizes | true with weaker hypotheses (`2 ≤ card I` is unneeded) |
| `recognition` | Theorem 1, $s\ge14$ | EQUAL; WEAKER in scope ($s\ge14$ instead of $s\ge6$) |
| `equiv_iff` | sentence after Theorem 1, $s\ge14$ | EQUAL |
| `paley17_twinFactor`, `paley19_twinFactor`, `instance_s18` | Lemma 4 at $(17,19)$ | non-vacuity instance; `paley p` uses $\chi(j-i)$, the transpose of Lemma 4's matrix at $p=19$; both are twin factors |
| (none) | $s=6,\dots,12$ (Section 2.4); $\mathcal A(H(A,C))$ as a direct product; Section 2.5; Sections 3 to 8 | NOT FORMALIZED |

## Notes

- The direct-product description of $\mathcal A(H(A,C))$ needs uniqueness of the triple; it is not stated in Lean.
- The formal proof differs from the paper at one step. For $s=14$ and four distinct indices on both sides, it bounds the strips of the skew factor of order 15 by the absolute row sums of the tournament on the four chosen indices, which total at most 10 (`tournament4`), instead of analysing the equality case. Paper Section 9 describes this.
- The reviews are process-separated AI reviews, not independent expert review.
