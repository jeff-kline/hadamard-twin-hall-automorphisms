# Claims-consistency audit of the restructured release, 13 December 2026

Process-separated Sonnet-tier auditor, read-only, on commit `17bdc96`. Scope: abstract, introduction, theorem statements, Section 8.4 and Role of AI in `paper/main.tex`; README; CITATION.cff; VERIFICATION.md; ADMISSION.md; audit/PRIOR-ART.md; Makefile targets, transcripts and code docstrings. Not covered: the proofs, external citation locators, `audit/reports/`.

Verified consistent: every theorem, lemma, section and corollary number on the records against the PDF (one exception, item 1); every count (14814 = (41·722+26)/2; 840, 6048, 15840, 17160; 8244 pairs and the eight listed, recomputed; 855036; 377580; 48620; six classes; 36 comparisons; the small-input counts); all hypotheses (q > 3, p > 31, s ≥ 6 except order 16, p > 11 outside Paley and binary Singer); the README introduction identical to the approved abstract; novelty labels across README, paper and PRIOR-ART; which computations enter proofs; title, author, version, date and candidate status; no process phrases in reader-facing prose; all local links; the PDF hash and the manifest.

| # | Finding | Label | Disposition |
| --- | --- | --- | --- |
| 1 | `code/verify-784.py` docstring cited Section 3.2; the count is in Section 2.5 | Error | Fixed |
| 2 | PRIOR-ART: "four nonexceptional orders below 144" (the orders are 36, 64, 100, 144) | Error | Fixed: orders listed |
| 3 | README Theorem 11 bullet dropped "possibly after complementing the graph and reversing the tournament together" | Overstatement | Fixed |
| 4 | Dependency list omitted the Hall case of Theorem 11 and Corollary 13, which inherit Theorem 3's dependencies | Understatement | Fixed in paper and README; the twin case of Theorem 11 and Corollary 12 rest on Theorem 2 |
| 5 | README AI sentence ("checked the claims against small cases") differed from the paper's Role of AI | Inconsistency | Fixed: paper wording |
| 6 | README and PRIOR-ART did not credit Baumert–Fredricksen (127 points) or combinatorial transfer (Theorem 11 group laws); README did not name Brouwer's table | Inconsistency | Fixed: credits and links added |
| 7 | Carlitz–McConnel vs "Lenstra's theorem" naming | Nit | PRIOR-ART now says "Carlitz–McConnel theorem, in Lenstra's form" |
| 8 | Abstract: "The proof uses sums of products of four rows" — for s ≤ 12 the proof uses computation | Nit | No change: the sentence is true as written and the abstract is author-approved; Section 1 and the README state the s ≤ 12 computation |
| 9 | README "For twin primes the translations…" lacked q > 3 | Nit | Fixed |
| 10 | `code/verify-127.py` docstring named only Section 8.3 | Nit | Fixed: Sections 1, 7.2 and 8.3 |
