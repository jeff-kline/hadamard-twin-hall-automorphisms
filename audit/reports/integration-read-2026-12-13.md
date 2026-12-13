# Cold read of the integrated recognition sections, 13 December 2026

Process-separated frontier-tier auditor; read the whole restructured `paper/main.tex` (not the README or audit records) and audited how Section 2.2's claim is used. About 2 CPU-minutes.

| Item | Verdict | Disposition |
| --- | --- | --- |
| Definitions (Section 1.1), $BB^{\mathsf T}=s^2I-J$, $H(-A,-C)=H(A,C)$, transposes | PASS; wording: make the symmetry condition part of the definition | Fixed |
| Theorem 1 and the direct product with the common sign | PASS | — |
| Sections 2.3–2.4, small sizes | PASS (orders 840, 6048, 15840, 17160 recomputed); wording: "equals after relabelling" | Fixed |
| Count at order 784 | PASS (recomputed 41/1, 722/26, 14814 from McKay's files) | — |
| Lemma 4 and Theorem 2 via Carlitz–McConnel (Lenstra 1990, Theorem 1 read; no size restriction) | PASS | — |
| Sections 4–8 after removing the twin use of Lemmas 5–7; Theorem 11 simplified test and twin-prime consequence | PASS; wording: say where Hall automorphisms act alike on points and blocks, and where the Hall border is fixed (Corollary 13) | Fixed |
| Section 7.2, Davis–Polhill–Smith–Swartz matrices as twin matrices | PASS for $\lvert G'\rvert=\lvert G\rvert+2$; GAP for $\lvert G'\rvert=\lvert G\rvert-2$: the printed set has two elements too many, so the axis must lie on the smaller factor | Fixed: the paper states the corrected set for that case and that in either case the development matrix is a twin Hadamard matrix |
| Dependency paragraph | PASS | — |
| Cross-references | PASS | — |

Not done by the auditor: wording of Ó Catháin–Stafford Conjecture 1 and of Problems 39/41 (checked in the earlier audits); a nauty spot check of Theorem 1 on a non-Paley pair at order 784 (CPU limit).
