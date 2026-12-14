# Lean prose check (14 December 2026)

A cold check of every reader-facing sentence that describes the Lean formalization, compared with the Lean source.

- **Checked:** tag `v1.0.0` (commit `9555bfc`). Files: `paper/main.tex` (abstract, introduction, Section 9, Role of AI), `README.md`, `lean/README.md`, `VERIFICATION.md`.
- **Compared with:** `lean/TwinHad/*.lean`, `lean/TwinHad.lean`, `lean/TwinHadAudit.lean`, `evidence/lean.txt`, `.github/workflows/lean.yml`.
- **Auditor:** a process-separated AI agent (Claude Opus 5.5) with read-only access, which did not build the Lean code. It was not shown the earlier statement review's verdict. It is not an independent human expert.
- **Timing:** the check ran after the v1.0.0 tag. It should have run before the tag, and the release skill now requires it to.

Verdict: v1.0.0 PASS WITH NOTES. The principal formal claim (`TwinHad.recognition` states Theorem 1 for even $s\ge14$ with no hypotheses beyond the theorem's, and its conclusion matches the prose clause by clause) is SUPPORTED. The check found six low-severity wording issues and suggested one optional precision edit; all seven are corrected in version 1.0.1 (tag `v1.0.1`, commit `b8ba914`).

## Disposition

The root agent checked each fix against the v1.0.1 text. No second cold check was run on v1.0.1. `CORRECTIONS.md` (version 1.0.1) groups these fixes into five items.

| Fix | Issue in v1.0.0 | v1.0.1 |
|---|---|---|
| 1 | Section 9 states the rook (grid) lemma without the hypotheses of `rook_product_form` | Section 9 states them: same side sizes, smaller side of at least two elements and fewer than the larger |
| 2 | `lean/README.md` calls the four-row sum invariant | It now says a signed equivalence multiplies the sum by the product of the four row signs, so only the absolute value is invariant |
| 3 | Equivalence criterion listed without its scope ($s\ge14$ in `equiv_iff`) | "for $s\ge14$" added in Section 9, `README.md` (twice) and `lean/README.md` |
| 4 | `README.md`: "the four-row facts of Sections 2.1 and 2.2" | Now "the four-row facts of Section 2.1 and the two exclusion statements of Section 2.2" |
| 5 | `lean/README.md`: description of `SignedEquiv` | Now "a bijection of rows with a sign for each row, and a bijection of columns with a sign for each column" |
| 6 | "follows Section 2"; incomplete list of the parts not formalized | Now "follows Sections 2.1 to 2.3" (Section 9 cites Sections 2.1–2.3 by label); the direct product and the count at order 784 are added to the list of parts not formalized |
| 7 | CI and axiom wording: "any axiom other than …" | `VERIFICATION.md` and `lean/README.md` now limit the axiom check to the 36 audited declarations. The optional edit, "Each of the 36 audited declarations, including every principal theorem, depends only on Lean's standard axioms", is in Section 9 and `README.md` |

## Report (verbatim)

The auditor's report follows exactly as delivered. Its line numbers refer to the v1.0.0 files.

## Lean-prose fidelity audit, v1.0.0 (read-only; nothing built, nothing edited)

**Bottom line:** I found no serious overstatement. The main claim holds. `TwinHad.recognition` (lean/TwinHad/Theorems.lean:17-26) states Theorem 1 for even s>=14, with nothing assumed beyond the theorem's own hypotheses, and its conclusion matches the prose clause by clause. The proof-route claim about s=14 and the Paley claim are also accurate. There are six low-severity wording issues and one optional precision edit, listed at the end with replacement text.

### Item 1: what `recognition` assumes and concludes
**Hypotheses.** It takes `hs : 14 ≤ s` and `IsTwinPair s A C`, `IsTwinPair s A' C'` (Defs.lean:23-29).
- `IsTwinPair` contains `Even s`, `card I + 1 = s`, `card X = s + 1` and `IsTwinFactor` for both factors.
- `IsTwinFactor` (Defs.lean:12-19) has: odd order, zero diagonal, ±1 off the diagonal, zero row sums, Gram = -1 off the diagonal, symmetric if the order is 1 mod 4 and skew if 3 mod 4. The diagonal of MMᵀ = mI−J follows automatically, and `mul_transpose` (Statements.lean:19) proves the matrix form. This is equivalent to the paper's definition.
- `twinH` (Defs.lean:35-45) matches the entry rule at main.tex:88-94, with the border `none` all ones.
- `SignedEquiv` (Defs.lean:51-58) has two bijections σ and τ, ±1 sign functions rs and cs, and the condition H'(σa)(τb) = rs a·cs b·H a b.
- The only extra assumptions are Fintype/DecidableEq instances, which are harmless.

**Conclusion.** It gives:
- σ none = none and τ none = none;
- ∀a, rs a = c and ∀b, cs b = c, with one c;
- the same map (i,x)↦(f i, g x) under both σ and τ;
- one ε, with A'(f i)(f j) = ε A i j and C'(g x)(g y) = ε C x y.

Verdict: **SUPPORTED** for main.tex:559 ("takes no hypotheses beyond…", "two factors are integer matrices…", "signed equivalence is a pair of bijections…", "The conclusion fixes…"), for README:24 and README:38, and for the final paragraph of lean/README.

### Claims table
| Location | Fragment | Verdict | Lean evidence |
|---|---|---|---|
| main.tex:36 abstract; README:7 | "from order 196 on it is proved, and the proof is formalized in Lean 4" | SUPPORTED | `recognition`, Theorems.lean:17 |
| main.tex:109 | "Section 9 describes a Lean formalization of the proof for s≥14" | SUPPORTED | same |
| main.tex:559 | recognition hypotheses and conclusion | SUPPORTED | Theorems.lean:17-26; Defs.lean:12-58 |
| main.tex:559; README:24,38; lean/README | converse | SUPPORTED, no hypotheses needed | `recognition_converse` Statements.lean:84; `tripleEquiv` :98 |
| same | equivalence criterion | OVERSTATED (scope not stated) | `equiv_iff` Theorems.lean:32 needs `14 ≤ s`. The paper's criterion holds for s≥6, and the list mixes it with unconditional items. |
| main.tex:559; README:24,38; lean/README | HHᵀ = s²I / "Hadamard matrix of order s²" | SUPPORTED (s≥4) | `twinH_hadamard` Statements.lean:45 |
| main.tex:559; lean/README | H(−A,−C) = H(A,C) | SUPPORTED, no hypotheses | `twinH_neg_neg` :51 |
| same | formula for Hᵀ | SUPPORTED | `twinH_transpose` :62 gives Hᵀ = H(−A,C). This equals H(A,−C) by neg_neg, so it is consistent with the paper's "whichever is skew". |
| main.tex:559 | "invariance of \|S\|" | SUPPORTED | `rowProdSum_equiv` :138 (S' = ∏rs·S, a stronger form); `abs_rowProdSum_map` Recover.lean:50 |
| lean/README ¶1 | "the invariance of the four-row sum under signed equivalence" | MISDESCRIBED | S itself is multiplied by the product of the row signs (`rowProdSum_equiv`). Only \|S\| is invariant. |
| main.tex:559; README:24; lean/README | value s²−4s on rectangles | SUPPORTED (exact signed value, s≥4) | `rect_value` :164 |
| main.tex:559; README:24; lean/README | two exclusion statements of §2.2 | SUPPORTED | `border_not_marked` :172; `finite_marked` :179 (s≥14) |
| README:38 | "the four-row facts of Sections 2.1 and 2.2" | OVERSTATED (mild) | The case lemmas (`bound3`, `bound4`, `case4a/b`, `case5`, `crude_I/X`) state only \|S\| < s²−4s. The displayed §2.2 bounds 1+9(s+1), s²−6s+24, (m−2)(n−4)+19 and s²−8s+56 are not stated, and the s=14 equality analysis is replaced. |
| main.tex:559 | grid bijection "with sides of different sizes, is a product of two bijections" | OVERSTATED (mild) | `rook_product_form` :198 also assumes `2 ≤ card I` and `card I < card X`, and maps I×X to I'×X' with matching side sizes. It needs only forward adjacency. The `2 ≤` hypothesis is mathematically unneeded (lean-fidelity.md:27) but is in the statement. |
| main.tex:559; README:24,38; lean/README | Paley inputs on 17 and 19 points meet the hypotheses at s=18 | SUPPORTED | `instance_s18` Instance.lean:62; `paley17_twinFactor` :42; `paley19_twinFactor` :52 (`decide +kernel`, which adds no axiom) |
| lean/README | `paley p` has entry χ(j−i); at p=19 it is the transpose of Lemma 4's matrix; both are twin factors | SUPPORTED | Instance.lean:10: for i≠j, j−i≠0, so the entry is 1 exactly when j−i is a nonzero square, i.e. χ(j−i). Lemma 4 (main.tex:229-230) is Lemma 4 because theorems and lemmas share one counter (Thm 1-3, then Lemma 4); it uses χ(i−j). χ₁₉(−1) = −1, so Lean's matrix is the transpose (and the negative) of Lemma 4's. That the transpose is a twin factor follows from `IsTwinFactor.neg` (Recover.lean:13). |
| main.tex:561; README:24; lean/README | s=14, four distinct indices on both sides: tournament on four vertices, absolute row sums total ≤10, lowers the bound by two, below the threshold | SUPPORTED | `tournament4` Case5.lean:19-22. In `case5` :119-143, at s=14 it is applied to C, which has order 15 and is skew (:121-124). The first-coordinate strip total drops from 12+8e (:91) to 10+8e (:125-137). With `key_ineq` this gives ≤ uv+39 = 138 < 140. (The bound 10 is true but not sharp; the true maximum is 8.) |
| main.tex:561; README:24 | "follows Section 2 with one difference" | SUPPORTED with a note | The recovery uses forward adjacency preservation plus `rook_clique_fst` (Rook.lean:13), not "maximal cliques and their sizes". The §2.2 cases are organized by image sizes and `oddSet`. These are presentation differences, not mathematical ones. "Section 2" also includes §2.4 and §2.5, which the formal proof does not cover. |
| main.tex:559; README:24,38; lean/README | s≤12, the direct product, the 784 count and §§3-8 not formalized | SUPPORTED | No such content in lean/. The README:24 list omits the 784 count and the direct product (see fix 6). |
| main.tex:561; README:38 | "Each/Every formal theorem depends only on Lean's standard axioms" | SUPPORTED (effectively) | evidence/lean.txt has 36 lines, in the same order as TwinHadAudit.lean, each a subset of {propext, Classical.choice, Quot.sound}. The list includes every principal declaration: the 12 pinned in Statements.lean, the 3 Paley/instance declarations, `recognition` and `equiv_iff`. A grep of the sources finds no `sorry`, `admit`, `native_decide`, `axiom`, `extern` or `implemented_by`. Helper lemmas outside the audited set are not printed. I did not rebuild, so whether lean.txt is current cannot be verified here. |
| lean/README Build; VERIFICATION:20 | workflow fails "on any placeholder or other axiom" / "on any axiom other than…" | OVERSTATED (mild) | lean.yml greps the source for placeholders and `^axiom ` declarations. The axiom-name check covers only the 36 declarations printed in axioms.txt. |
| VERIFICATION:20 | Lean v4.36.0, Mathlib revision fc4f59e; 36 declarations; the lean branch at 23fed10 differs only in package version | SUPPORTED | lean-toolchain; lake-manifest.json:10. `git diff 23fed10 HEAD -- lean` shows only lakefile.toml (version 0.2.0→1.0.0) plus the added lean/README.md. CI run IDs 49200386098 and 49212791829 cannot be checked offline. |
| main.tex:565-568 Role of AI | the kernel checks the proofs; AI reviews compared the statements | SUPPORTED (background) | audit/lean-fidelity.md |

### Required fixes, ranked by severity (all low)
1. **main.tex:559, rook lemma.** Replace "and the fact that a bijection of the product grid that preserves sharing a coordinate, with sides of different sizes, is a product of two bijections" with: "and the fact that a bijection between product grids with the same side sizes, the two sides of different sizes and the smaller of size at least two, that maps points sharing a coordinate to points sharing a coordinate, is a product of two bijections".
2. **lean/README ¶1.** Replace "the invariance of the four-row sum under signed equivalence" with: "the rule that a signed equivalence multiplies the four-row sum by the product of the four row signs, so its absolute value is invariant".
3. **Equivalence-criterion scope.**
   - main.tex:559: "the equivalence criterion stated after it" → "the equivalence criterion stated after it, for $s\ge14$".
   - README:24: same change.
   - README:38: "the equivalence criterion" → "the equivalence criterion for $s\ge14$".
   - lean/README ¶1: "the equivalence criterion stated after it" → "the equivalence criterion stated after it (for $s\ge14$)".
4. **README:38.** "and the four-row facts of Sections 2.1 and 2.2" → "the four-row facts of Section 2.1 and the two exclusion statements of Section 2.2".
5. **lean/README, Defs bullet.** "(`SignedEquiv`: a bijection with signs on rows and one on columns)" → "(`SignedEquiv`: a bijection of rows with a sign for each row, and a bijection of columns with a sign for each column)".
6. **README:24, last two sentences.**
   - "The formal proof follows Section 2 except at one step…" → "The formal proof follows Sections 2.1 to 2.3 except at one step…".
   - "The computer-verified cases $s\le12$ and the later theorems are not formalized." → "The computer-verified cases $s\le12$, the description of the signed group as a direct product, the count at order 784 and Sections 3 to 8 are not formalized."
   - Optionally, main.tex:561 "follows Section~\ref{twinsec2}" → "follows Sections 2.1--2.3".
7. **VERIFICATION:20 and lean/README Build.**
   - VERIFICATION: "or on any axiom other than `propext`, `Classical.choice` and `Quot.sound`" → "or if any of the 36 audited declarations uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`".
   - lean/README: "fails on any placeholder or other axiom" → "fails on any placeholder or axiom declaration, or if an audited declaration uses another axiom".

**Optional precision edit (not an error):** main.tex:561 and README:38. "Each/Every formal theorem depends only on Lean's standard axioms" → "Each of the 36 audited declarations, including every principal theorem, depends only on Lean's standard axioms." The current wording is accurate in practice, because no source of other axioms exists in the code, but the printed evidence covers 36 declarations, not every lemma.
