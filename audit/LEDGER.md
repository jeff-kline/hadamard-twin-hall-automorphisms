# Audit ledger

Reviews are process-separated AI reviews, not independent expert peer review. Findings and dispositions are recorded here.

## Drafting workspace, 12 December 2026

| Review | Scope | Outcome |
| --- | --- | --- |
| Three statement-packet attacks on draft 7 | Bare statements of the twin theorem, the regular-group and product claims, and the prime-order claims; no proofs shown; small exact checks | All three INITIAL NOT-BROKEN. They found a misprinted triple in the source of Davis, Polhill, Smith and Swartz at 6561·6563 points. These are attacks on statements, not proof verdicts. [Notes](initial-attacks-2026-12-12.md) |
| Editorial pass on draft 9 | Abstract and introduction | Restored the main point and removed the elementary Fano exposition (draft 10). Draft 11 then added Theorem 8 as a section, the program and its tests |

## Release candidate, 12 December 2026

| Check | Outcome |
| --- | --- |
| `make verify` (Python 3.9.6, standard library) | Transcript MATCH, about 5 s |
| `make verify-graphs` (pynauty 2.8.8.1) | All three transcripts from the drafting workspace reproduced byte for byte, about 23 s |
| `make paper` twice | Byte-identical PDF; fonts all Type 1; author name, ligatures and accented names extract |
| Root-agent GitHub prior-art searches | See [search log](P1-SEARCH-LOG.md); nothing relevant found |
| Release edits to the paper | Title page and header set to version 0.1.0; standard Role of AI section added; repository link for the program; two typos fixed (a comma for a full stop after the display in Theorem 1, and $\mathbb F_p$ for $\mathbb F_q$ in the restatement of Problem 39) |

## Audits, 13 December 2026

| Review | Outcome | Report |
| --- | --- | --- |
| Cold proof audit A, Sections 1.1–3 and Theorem 1 (frontier tier) | No gap or error; citation notes on Lemma 3 and the Carlitz attribution; wording at the orbit-merging step | [report](reports/proof-audit-A-2026-12-13.md) |
| Cold proof audit B, Theorems 2, 8, 9, Corollaries 10, 11, Section 7.3, Problem 38 (frontier tier) | No gap or error; notes that Theorem 8's affine case rests on Moorhouse's unpublished preprint, that the paper silently corrects $\mathbb F_p$ to $\mathbb F_q$ in Problem 39, and some notation overloads | [report](reports/proof-audit-B-2026-12-13.md) |
| Claims and citation audit (Sonnet tier) | One wrong locator, four overstatements, two section-reference errors | [report](reports/claims-citations-2026-12-13.md) |
| Pre-publication prior-work rescan (Sonnet tier) | Nothing overlapping found | [report](reports/prior-art-rescan-2026-12-13.md) |

Paper changes after the audits: Lemma 3 cites Ó Catháin–Stafford Lemma 8; the Carlitz–McConnel attribution; "two points on a common line parallel to the first or the second axis"; "so $x$ is even" for the Hall prime; the restatement of Problem 39 notes the source's $\mathbb F_p$; Moorhouse marked as an unpublished preprint where used; title page re-dated to 13 December 2026. No statement or proof changed. The README states the Moorhouse dependency.

Added on 2026-12-13 at the author's request: a sentence at the end of "The idea of the proof" stating that, apart from the equivalence test in Theorem 8, the proofs depend on the classification of finite simple groups through Kantor (1985), Ito (via Ó Catháin 2012, Theorem 10) and Moorhouse, and that Moorhouse's paper is a preprint; the README sentence matches. Checked against the sources: Kantor states that his theorem is "a simple consequence of the classification of finite simple groups"; Moorhouse states that his result relies on the classification of finite 2-transitive groups and thereby on the classification of finite simple groups, and that Ito's 1979 proof used the list of 2-transitive groups then known, now known to be complete.

## Items from the candidate plan

1. Author approval of the abstract and README introduction: approved on 2026-12-13 (the draft-11 abstract, verbatim as the README introduction). [Approved text](approved-prose-2026-12-13.md)
2. Cold proof audit, priority order: Section 3 (coordinate recovery for twins), Theorem 8 (the Sylow alignment and the doubly transitive step), Corollary 10, Theorem 9, Section 4 (Hall), Section 2 (fixed border).
3. Claims-consistency audit of README, abstract, introduction and this record.
4. Citation audit: theorem and page numbers in the cited sources, in particular Conjecture 1 of Ó Catháin–Stafford (scope $q>3$), Problems 38, 39 and 41 and the closing remark of Ó Catháin 2013, Corollary 24 of the DCU copy of Ó Catháin 2012, Theorems 4.6 and 5.3 of Davis, Polhill, Smith and Swartz.
5. Replay from a clean extraction of the candidate commit.

## Restructure around the recognition theorem, 13 December 2026

The author asked to incorporate the twin recognition theorem, proposed in a three-page note (`reviews/twin-recognition-2026-12-13/`), and to restructure the paper for the best content and messaging, keeping the repository private and making one release.

| Step | Outcome | Record |
| --- | --- | --- |
| Fresh referee read of the earlier draft (frontier tier, cold) | No error; recommended leading with the twin coordinate recovery, a precise dependency sentence, Problem 38 credit to Bugeaud–Mignotte–Siksek, Bays–Lambossy and Kantor 1969 credit, the simplified regular-subgroup test, examples A–C defined, and generalizing to the Stanton–Sprott construction | conversation record |
| Cold two-stage audit of the recognition proof (frontier tier) | PROVED as written; two wording suggestions applied | [report](reports/recognition-proof-audit-2026-12-13.md) |
| Targeted prior-work search (Sonnet tier) | Construction credited to Stanton–Sprott and Davis–Polhill–Smith–Swartz Theorem 5.3; no recognition result found | [report](reports/recognition-prior-art-2026-12-13.md) |
| Root-agent computations | Small inputs unique at 5, 7, 9, 11, 13 (exhaustive, 74 s); 41/1 graphs and 722/26 tournaments, count 14814 at order 784; simplified regular-subgroup test checked for all 8244 twin prime power pairs below $10^6$ (eight with a nonabelian regular subgroup) | `make verify-inputs`, `make verify-784`, `make verify` |
| Cold read of the integrated sections (frontier tier) | No error; one gap (the $\lvert G'\rvert=\lvert G\rvert-2$ case of the Davis–Polhill–Smith–Swartz formula) and three wording points, all fixed | [report](reports/integration-read-2026-12-13.md) |
| Claims-consistency audit of commit 17bdc96 (Sonnet tier) | Two wrong references, one dropped caveat, an incomplete dependency list, missing credits for Baumert–Fredricksen and combinatorial transfer, four nits; all fixed except one nit on approved text | [report](reports/claims-restructured-2026-12-13.md) |
| Clean-extraction replays of commits 17bdc96 and 4530d30 | `make paper` byte-identical to the recorded PDF; `verify`, `verify-graphs`, `verify-inputs`, `verify-784` all MATCH | VERIFICATION.md |
| Lean formalization merged for v1.0.0 (2026-12-13) | Theorem 1 for $s\ge14$ machine-checked, 36 declarations on standard axioms (run 49200386098, commit 23fed10); cold statement reviews PASS WITH NOTES and `equiv_iff` EQUAL; wording says $s\le12$ verified by computer, $s\ge14$ proved and formalized | [statement review](lean-fidelity.md), VERIFICATION.md |
| Cold Lean prose check of v1.0.0 (2026-12-14) | Principal formal claim SUPPORTED; six low-severity wording issues and one optional edit, all corrected in v1.0.1 | [report](lean-prose-check.md), CORRECTIONS.md |

Paper changes: new title; new abstract and introduction (to be approved by the author); Section 2 proves Theorem 1 (twin Hadamard matrices determine their factors) and counts the matrices at order 784; Section 3 derives the twin prime power theorem (now Theorem 2) from Theorem 1 and Carlitz–McConnel, replacing the earlier coordinate-recovery proof and its use of Kantor's and Ito's classifications for twins; Lemmas on doubly transitive actions moved to Section 4 for Hall and prime order; Theorem 11 gains the simplified test $p\mid ab$, $\ell\mid ab$ or $\ell=3$ and the twin-prime consequence; Section 7.2 compares the Davis–Polhill–Smith–Swartz examples with one another via Theorem 1; Problem 38 credited as settled earlier; Bays–Lambossy and Kantor 1969 cited; examples A–C defined by doubling-orbit representatives; the dependency sentence states which results use which classification. The cyclic equivalence note (`reviews/twin-hall-cyclic-2026-12-13/`) was reviewed and kept out of this paper, as better suited to a separate note.
