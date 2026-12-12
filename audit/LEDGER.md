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

## Pending before the candidate is frozen

1. Author approval of the abstract and README introduction.
2. Cold proof audit, priority order: Section 3 (coordinate recovery for twins), Theorem 8 (the Sylow alignment and the doubly transitive step), Corollary 10, Theorem 9, Section 4 (Hall), Section 2 (fixed border).
3. Claims-consistency audit of README, abstract, introduction and this record.
4. Citation audit: theorem and page numbers in the cited sources, in particular Conjecture 1 of Ó Catháin–Stafford (scope $q>3$), Problems 38, 39 and 41 and the closing remark of Ó Catháin 2013, Corollary 24 of the DCU copy of Ó Catháin 2012, Theorems 4.6 and 5.3 of Davis, Polhill, Smith and Swartz.
5. Replay from a clean extraction of the candidate commit.
