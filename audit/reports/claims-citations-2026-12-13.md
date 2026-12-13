# Claims-consistency and citation audit, 13 December 2026

Process-separated AI review (Sonnet tier), read-only, on candidate commit 1670471. Condensed from the auditor's report; dispositions by the root agent.

| # | Label | Finding | Disposition |
| --- | --- | --- | --- |
| F1 | error (locator) | Proof of Lemma 3 cites [OCS, Lemma 11] for transitivity of the translations on the other rows; Lemma 11 states that cocyclicity forces a doubly transitive row action. The fact used is Lemma 8 (the developing group acts regularly), with Lemma 9 for the bordered matrix. Root agent confirmed against the author manuscript. | Fix in the paper (deferred until the proof audits return) |
| F2 | sharpening | README said the orders at all nine parameters of Section 7.4 agree with earlier computations; only the four twin pairs (5,7)–(11,13) and the 43-point Hall design were computed earlier. | Fixed in README |
| F3 | sharpening | README and PRIOR-ART called Pálfy "the design half of Theorem 8"; Theorem 8 as printed has no design clause, the reduction is the prose opening Section 5. | Fixed in README and PRIOR-ART |
| F4 | missing hypothesis | README bullet for Corollary 10 omitted $p$ odd, $t\ge2$, the element of order $p^t$, and the product form $P\times Q$. | Fixed in README |
| F5 | error (section) | VERIFICATION placed the Fano count and twin-size arithmetic in Section 6.1; they are in Section 1 and Section 6.2. | Fixed |
| F6 | documentation | VERIFICATION did not say which script checks (81,83), (727,729), (6561,6563). | Fixed (verify-127.py) |
| F7 | sharpening | Conjecture 1 as printed has no hypothesis on $q$ and fails at (3,5); the paper's "for $q>3$" with "the group at (3,5) is larger" is correct. | No change needed |
| F8 | sharpening | "Carlitz's theorem [Lenstra, Theorem 1]": Lenstra's Theorem 1 is McConnel's general form, Carlitz the order-2 case. | Fix in the paper (deferred) |
| F9 | documentation | Günther writes $p=4x^2+27$; with $x$ even the forms agree. | Optional "(with $x$ even)" in the paper (deferred) |
| F10 | documentation | Crnković 2007 URL folder says 2008, volume 7 is 2007; source not accessible (HTTP 403). | Left as is; noted |
| F11 | documentation | Repository URL 404 while private. | Expected; recheck after publication |
| F12 | documentation | MANIFEST stale after the ledger edit. | Regenerated |
| F13 | sharpening | ADMISSION reach sentence did not carry Theorem 8's group-formula hypotheses. | Fixed |
| F14 | documentation | CITATION.cff lacks DOI and date (pending by design). | At release |

Verified by the auditor: printed numbering on every surface; identical hypotheses across surfaces; counts 889/1778, 48620, 80, six classes, 36 comparisons, entries 16/17/20; Theorem 1's order reproduces OCS Table 1; Ó Catháin 2013 Problems 38, 39, 41, Theorems 37 and 45, Remark 15, and the closing remark on p. 18; Ó Catháin 2012 Theorem 10, Corollary 24, Theorem 54; thesis Problems 6.18–6.19; DPSS Theorems 4.6 and 5.3 and the p. 415 examples; BMS Theorem 1, row D=27; Moorhouse Theorem 1.2 and Section 5; Günther Theorem 3.5.8 and p. 70 footnote 4; Gordon–Schmidt Result 1.3; Crnković 2002 (301, 903); bibliography DOIs via Crossref.

Not accessed: Crnković 2007 (HTTP 403 on both mirrors); Pálfy 1987 content (paywalled, metadata only).
