# Prior work for the twin recognition theorem, 13 December 2026

Process-separated searcher (Sonnet tier), followed by root-agent checks. READ means the source text was read; secondary means a search result or a later source.

## Findings

1. **The construction.** Davis, Polhill, Smith and Swartz, *Nonabelian partial difference sets constructed using abelian techniques*, Algebr. Comb. 8 (2025) 399–419 (arXiv:2307.15648v1), Theorem 5.3 (READ): a Paley-type partial difference set in $G$ and a skew Hadamard difference set in $G'$ with $|G'|=|G|\pm2$ give a difference set in $G\times G'$ "in the Stanton-Sprott (Twin prime power) family". The proof (case $|G'|=|G|+2$, the other "extremely similar") uses $G+DD'+D^cD'^{(-1)}$ with $D^c=G-1_G-D$. The root agent expanded the development matrix: it is the twin Hadamard matrix of the Cayley conference graph of $(G,D)$ and the Cayley doubly regular tournament of $(G',D')$. The paper credits this and Stanton–Sprott (1958, Canad. J. Math. 10, 73–77; bibliographic data verified, text not read). The matrix formula for arbitrary (non-Cayley) inputs was not found, and the paper does not claim it as new.
2. **Recognition, equivalence or automorphism results for the product.** Not found in the corpus searched. Ó Catháin's thesis (READ) restates Ó Catháin–Stafford Conjecture 1 for the field case only and says the automorphism groups of the twin designs had not been described. Ó Catháin 2012 (READ) classifies the non-affine doubly transitive cases only. The combinatorial-transfer preprint arXiv:2407.18385 (READ) contains no twin construction.
3. **Catalogue facts.**
   - Conference graphs on 29 vertices: 41, complete (Brouwer's table: "complete enumeration by Bussemaker & Spence"; McKay's page lists 41); the distance-regular graphs page states the Paley graph is the only self-complementary one. The root agent recomputed: 41 classes, one self-complementary (`code/verify-784.py`).
   - Doubly regular tournaments on 27 vertices: McKay's digraph page lists 722, credited "Ted Spence was the first to find them up to 27 vertices but I have recomputed them". No separate completeness proof was located. The root agent recomputed 722 classes, closed under reversal, 26 self-converse.
   - Uniqueness of the small inputs (graphs on 5, 9, 13 vertices; tournaments on 7, 11): tournaments READ on McKay's page; graphs secondary only. The root agent confirmed all five by exhaustive search (`code/verify-small-inputs.py`).
4. **Fast-follow scan.** GitHub repository and code searches with positive controls (`hadamard-twin-hall`; `CirculantHadamard --owner openai`), arXiv API, Zenodo API (noisy, treated as inconclusive), Hexagon RSS (latest 50 items only) and aiXiv (client-rendered, weak): nothing resembling the recognition theorem; only the author's own private repository surfaced.

## Not performed or not read

Seberry–Wallis (1972), Baumert's *Cyclic Difference Sets* (1971, pp. 131–142), Gruner (1939), Whiteman (1962), Ionin–Kharaghani, Ding–Wang–Xiang, Bussemaker–Mathon–Seidel (1981), Kharaghani–Tayfeh-Rezaie, and counts of inequivalent Hadamard matrices of order 784 from switching. Absence of a recognition result there is not established.

## Dispositions

- Credit Stanton–Sprott and Davis–Polhill–Smith–Swartz Theorem 5.3 for the construction; state that the arbitrary-input formula is not claimed as new (paper, Section 1; README, *What is new*).
- Cite McKay's catalogues and Brouwer's table for the inputs, with our recomputations.
- Use Theorem 1 to compare the Davis–Polhill–Smith–Swartz examples with one another (paper, Section 7.2).
