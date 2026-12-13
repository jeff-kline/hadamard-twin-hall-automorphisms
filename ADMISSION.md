# Release record

Current verdict: NOT YET ADMITTED

December 13, 2026. This is the local candidate for version 0.1.0 of *Automorphism groups of twin prime power and Hall sextic residue Hadamard matrices*. Jeffery Kline's [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) governs the release decision. Independent human expert review remains outstanding.

| Gate | Result | Evidence |
| --- | --- | --- |
| P1 · Prior work and attribution | PARTIAL | Searches of 2026-12-12 and the pre-publication rescan of 2026-12-13 (OpenAlex, Semantic Scholar, zbMATH, arXiv, Hexagon, aiXiv, GitHub) found no statement of the results. Google Scholar was blocked, MathSciNet was not searched, and two Zenodo records were not accessible. [Prior work](audit/PRIOR-ART.md) |
| A1 · Claims and verification | PASS | Two cold proof audits (Sections 1.1–3; Sections 4–7) found no gap or error; a claims and citation audit found one wrong locator and four overstatements, all fixed. [Audit ledger](audit/LEDGER.md) |
| R1 · Reproduction and archive | PARTIAL | Both verification targets and the PDF reproduce in the working tree. Clean-extraction replay, public tag, archive byte comparison and DOI remain pending. [Verification](VERIFICATION.md) |

Obstacle: Ó Catháin and Stafford left the general twin formula as Conjecture 1, and Ó Catháin's thesis (Problems 6.18 and 6.19) and 2013 paper (Problems 39 and 41) left both full groups open; the thesis names the two systems of imprimitivity as the route. The paper's mechanism recovers the field coordinates from incidence alone. Reach: Corollary 11 answers the separate question at the end of Ó Catháin's 2013 paper, the equivalence test of Theorem 8 applies to every prime order (its group formulas need $p>11$ outside the Paley and binary Singer classes) and separates the six 127-point classes, and Corollary 10 applies to the 2025 metacyclic difference sets of Davis, Polhill, Smith and Swartz.

The intended repository is `jeff-kline/hadamard-twin-hall-automorphisms`, private until the author decides otherwise. The planned archive route uses Zenodo's GitHub integration. The author controls repository visibility, public push, tag, release and any result-site update, and enables the integration in Zenodo. Admission requires a public archive with verified version metadata and file identity.
