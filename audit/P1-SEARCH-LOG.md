# Prior-work search log

Each entry gives the date, the source and the query or method. A search that failed or was not run is marked NOT PERFORMED; it is not counted as a negative result.

## 12 December 2026, drafting workspace

Recorded in the drafting session's priority note and summarized here.

| Source | Query or method | Outcome |
| --- | --- | --- |
| OpenAlex | works citing Ó Catháin–Stafford 2010 (9 records), Ó Catháin 2012 (7), Ó Catháin 2013 (3) | Screened by title and metadata, with targeted full-text checks; no full-group formula for either family |
| Semantic Scholar | citing works of the same three papers | Duplicates and unrelated items; nothing further |
| OpenCitations | by DOI | Nothing further |
| OpenAlex keyword | "twin prime power" with "automorphism" (22) and "multiplier" (23); "Hall sextic" with "automorphism" (6) and "multiplier group" (2); "sextic residue" with "Hadamard" and "automorphism" (6) | No statement of Theorem 1 or 2 |
| arXiv full text and public web | Stanton–Sprott, Whiteman, twin primes, HSR, TPP, Paley, Singer, cyclic designs, problem numbers, named authors | No statement of Theorem 1 or 2 |
| Hexagon | "twin prime power", "Hall sextic" (no hits); "Hadamard" (58 works screened) | Nothing relevant |
| aiXiv | family names and "Hadamard" | Nothing relevant |
| Ó Catháin's publication list and OpenAlex author record | ORCID 0000-0002-7963-9688 | Nothing later on these questions |
| MathSciNet, zbMATH, Google Scholar | citation searches | NOT PERFORMED |

## 12 December 2026, release candidate (root agent)

GitHub code and repository search with `gh`, terms passed as separate arguments. Positive control first.

| Query | Outcome |
| --- | --- |
| `gh search code CirculantHadamard --owner openai` (control) | Hits in `openai/math`; code search working |
| `gh search code Cathain Stafford twin` | dblp entries for the 2010 paper; a text copy of Ó Catháin 2012 in `Oichkatzelesfrettschen/gororoba-documents-public`; unrelated name lists |
| `gh search code Cathain Stafford conjecture hadamard` | Bibliographies only |
| `gh search code "twin prime power" automorphism` | Sage difference-family code, the PAG GAP package (Krčadinac), metadata of the 2010 paper; no group determination |
| `gh search code "sextic residue" automorphism` | Unrelated number theory; the same Ó Catháin 2012 copy |
| `gh search code "Hall sextic" hadamard` | No hits |
| `gh search code "Problem 41" "twin prime"` | Unrelated |
| `gh search code Baumert inequivalence "difference sets" automorphism` | Two competition submissions in `RSI-Labs/The-Last-Math-Competition` (10 October 2026, items 00000006338 and 00000008412) citing Ó Catháin 2013; read in full: they refute two multiplier conjectures with a $(21,5,1)$ and a $(27,13,6)$ difference set; unrelated to the full-group questions |
| `gh search repos twin prime power hadamard` | No hits |
| `gh search repos hadamard automorphism group` | `tuomovaltonen/Equivalence-of-CHMs-Public` (general algorithms); the author's own order-18 Jacobi repository (unrelated) |
| `gh search repos sextic residue difference set` | No hits |
| `lefttosolve2/open-math-agents` pull request 129286 (30 November 2026), read via `gh api` | Proves the difference-set property of the twin prime power sets for the Hadamard-conjecture tree; does not address automorphism groups |

## Still to run before the repository is made public

- Hexagon all-submissions feed (`https://hexagonmath.org/rss/all`) and aiXiv live listings, rescan.
- arXiv math.CO listings since 1 November 2026.
- zbMATH and Google Scholar citing works for the three Ó Catháin anchors.
- Semantic Scholar and OpenAlex citing works, refreshed.
