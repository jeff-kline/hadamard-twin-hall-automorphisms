# Approved title and abstract, restructured paper, 13 December 2026

Approved by the author on 2026-12-13 ("approved"; one sentence on nonabelian developments revised and approved the same day; the first sentence revised the same day to attribute the construction to Stanton–Sprott and Davis–Polhill–Smith–Swartz, approved; the coined term "twin Hadamard matrix" flagged and the classification remark moved to the twin groups sentence, approved the same day; the order-784 sentence reworded as an example, approved; paragraphs 1–2 reordered to open with the Ó Catháin–Stafford conjecture, approved ("much better")), after the title "Twin Hadamard matrices determine their factors" was accepted. The README introduction is the same text. This supersedes [the earlier approved text](approved-prose-2026-12-13.md).

Version 1.0.0 adds the Lean sentence above. The author asked on 2026-12-13 that the abstract say the theorem is computed below order 196 and proved above, and that the same message be carried to every place where Lean is discussed; the rest of the Lean prose (README bullet and paragraph, Section 9, introduction pointer, Role of AI) was approved the same day ("rest is approved to push to private").

## Title

Twin Hadamard matrices determine their factors

## Abstract (paper source)

```latex
\'O Cath\'ain and Stafford conjectured the full automorphism group of the twin prime power Hadamard matrices. We prove it as a consequence of a more general theorem. The formula behind these matrices, due to Stanton and Sprott, combines any conference graph with any doubly regular tournament whose orders differ by two; Davis, Polhill, Smith and Swartz used it with Cayley inputs. Except at order $16$, the resulting matrix, which we call a twin Hadamard matrix, determines both inputs: every signed equivalence between two such matrices comes from isomorphisms of the inputs, possibly complementing the graph and reversing the tournament together. The proof uses sums of products of four rows and does not depend on the classification of finite simple groups. Below order $196$ the theorem is verified by computer; from order $196$ on it is proved, and the proof is formalized in Lean~4. For example, the published catalogues give $14\,814$ inequivalent twin Hadamard matrices of order $784$.

For the Paley inputs from twin prime powers $q$ and $q+2$, this proves the conjectured formula for $q>3$ and determines the full automorphism groups of the designs. We also determine both groups for Hall's sextic residue difference sets on $p>31$ points. Together these answer Problems~39 and~41 of \'O Cath\'ain. We determine when a twin prime power design can also be developed from a difference set in a nonabelian group.

For Hadamard difference sets in a group of prime order $p$, the bordered matrices are signed equivalent exactly when a scaling and a translation carry one set to the other, so $p-1$ scalings decide equivalence. Finally, the Singer, Paley, twin and Hall families have no coincidences among their designs or matrices beyond those among their difference sets, answering \'O Cath\'ain's closing question.
```

## Version 1.0.1 (14 December 2026)

The author approved the v1.0.1 Lean scope corrections (Section 9, README bullet and Lean paragraph, Lean README, VERIFICATION, CORRECTIONS entry, status line) on 2026-12-14 ("approved"). The abstract is unchanged from version 1.0.0.
