# Lean formalization

Theorem 1 of the paper is verified by computer below order 196 ($s\le12$) and proved from order 196 on ($s\ge14$). This directory formalizes that proof in Lean 4 with Mathlib for every even $s\ge14$. It also proves the converse in Theorem 1, the equivalence criterion stated after it (for $s\ge14$), the facts that $H(A,C)$ is a Hadamard matrix of order $s^2$, that $H(-A,-C)=H(A,C)$ and the formula for $H(A,C)^{\mathsf T}$, the rule that a signed equivalence multiplies the four-row sum by the product of the four row signs, so that its absolute value is invariant, its value $s^2-4s$ on rectangles, and the two exclusion statements of Section 2.2. The cases $s=6$, 8, 10 and 12 (Section 2.4, verified by computer), the description of the signed group as a direct product, the count at order 784 (Section 2.5) and Sections 3 to 8 are not formalized.

- `TwinHad/Defs.lean` defines twin factors (`IsTwinFactor`: zero diagonal, signs off it, zero row sums, $MM^{\mathsf T}=mI-J$, symmetric for $m\equiv1$ and skew for $m\equiv3$ modulo 4), twin pairs (`IsTwinPair`), the matrix $H(A,C)$ (`twinH`, with the border as the index `none`), signed equivalences (`SignedEquiv`: a bijection of rows with a sign for each row, and a bijection of columns with a sign for each column), the four-row sum (`rowProdSum`) and the relation of sharing a coordinate (`rookAdj`).
- `TwinHad/Statements.lean` states and proves the facts of Section 1 and Section 2.1 (`IsTwinFactor.mul_transpose`, `twinH_hadamard`, `twinH_neg_neg`, `twinH_transpose`, `recognition_converse`, `tripleEquiv`, `rowProdSum_equiv`, `rect_value`), the two exclusion statements of Section 2.2 (`border_not_marked`, `finite_marked`) and the grid lemma used in Section 2.3 (`rook_product_form`).
- `TwinHad/Theorems.lean` states and proves Theorem 1 for $s\ge14$ (`recognition`) and the equivalence criterion (`equiv_iff`).
- `TwinHad/Instance.lean` checks that the Paley matrices on 17 and 19 points are twin factors and form a twin pair at $s=18$ (`instance_s18`), so the hypotheses can be met. Its matrix `paley p` has entry $\chi(j-i)$ at $(i,j)$; for $p=19$ this is the transpose of the matrix in Lemma 4 of the paper, and both are twin factors.
- The other files hold the proofs. The exclusion statements follow the case analysis of Section 2.2 (`Bounds`, `OddSet`, `CasePairs`, `Case3`, `Case5`, `Exclude`), and the recovery follows Section 2.3 (`Rook`, `Recover`). At $s=14$ with four distinct indices on both sides, `Case5` uses `tournament4` (the absolute row sums of a tournament on four vertices total at most 10) instead of the paper's analysis of the equality case.

`TwinHad.recognition` states: for even $s\ge14$, twin pairs $(A,C)$ and $(A',C')$ on finite index sets of sizes $s-1$ and $s+1$, and a signed equivalence $E$ from $H(A,C)$ to $H(A',C')$, the equivalence fixes the border row and column, every row sign and column sign equals one sign $c$, and there are bijections $f$, $g$ and one sign $\epsilon$ with $E$ sending row and column $(i,x)$ to $(f(i),g(x))$, $A'(f(i),f(j))=\epsilon A(i,j)$ and $C'(g(x),g(y))=\epsilon C(x,y)$. It takes no hypotheses beyond these.

## Build

With [elan](https://github.com/leanprover/elan) installed, run `make lean` in the repository root, or in this directory

```sh
lake exe cache get
lake build TwinHad
lake env lean TwinHadAudit.lean
```

The toolchain is pinned in `lean-toolchain` (Lean v4.36.0) and Mathlib in `lake-manifest.json` (tag v4.36.0). The last command prints the axioms of each principal declaration; every one depends only on `propext`, `Classical.choice` and `Quot.sound`, or a subset of them. The expected output is in [`../evidence/lean.txt`](../evidence/lean.txt). The workflow `.github/workflows/lean.yml` runs the same build and fails on any placeholder or axiom declaration, or if an audited declaration uses another axiom. The development rounds are recorded in [`../rounds/`](../rounds/).

[Statement review](../audit/lean-fidelity.md)
