# Reproducing the paper

From the repository root run `make verify PYTHON=/path/to/python3`. It needs make and Python 3.9 or later, standard library only; no downloads or searches are needed. It runs on one core in about 5 seconds and compares its complete output with the [expected transcript](code/checks/expected.txt). Run Python with assertions enabled (no `-O`); the scripts refuse to run otherwise.

- [`code/test_prime_hadamard.py`](code/test_prime_hadamard.py) tests the comparison program [`code/prime_hadamard.py`](code/prime_hadamard.py) (Theorem 8 and the procedure after it). It enumerates every subset of size $(p-1)/2$ for $p=3,7,11,19$, checks the difference counts independently of the program, and confirms one class at each prime. It loads the 127-point orbit search from `verify-127.py`, checks the examples A, B and C (fourteenth canonical entries 16, 17 and 20, groups of orders 889 and 1778), compares all 36 ordered pairs of the six classes, checks every multiplier list against a brute-force translation test, checks explicit affine witnesses, and checks that invalid inputs are rejected.
- [`code/verify-127.py`](code/verify-127.py) enumerates the $\binom{18}{9}=48620$ unions of nine doubling orbits modulo 127, tests all 126 nonzero differences, and finds 80 sets of sum zero in six classes: Singer, Paley, Hall and three others with seven multipliers each (Section 7.3). It also checks the Fano-plane count in Section 1 and, for the twin sizes $(81,83)$, $(727,729)$ and $(6561,6563)$ in Section 6.2, primality, the gcd of Theorem 9 and the bound on the order of an element of the factor of order $3^{2t}$.
- [`code/verify-regular-groups.py`](code/verify-regular-groups.py) checks the gcd criterion of Theorem 9 at $q=5,7,9,11,25,27,81$ and builds the nonabelian regular group laws at $(7,9)$, $(25,27)$ and $(27,29)$, checking closure, the labelled blocks and the commutation pattern.
- The two command-line examples print the JSON output of `prime_hadamard.py` for $\lbrace 0,1,3\rbrace$ against $\lbrace 1,2,4\rbrace$ modulo 7 and for examples A and B modulo 127.

`make verify-graphs` (pynauty 2.8.8.1, about 25 seconds on one core) reruns the three scripts with `--graphs`. They build the incidence graph of each design and the signed double cover of each bordered matrix and count colour-preserving automorphisms with nauty, without supplying any automorphisms; for the 127-point Singer class the order is the product of orbit lengths along a stabilizer chain. Each output is compared with its transcript: [prime](code/checks/prime-graphs.txt), [127 points](code/checks/127-graphs.txt), [twin and Hall](code/checks/regular-graphs.txt). No proof in the paper uses these computations.

Run `make paper` to rebuild [the PDF](paper/main.pdf) with pdfLaTeX (packages geometry, amsmath, amssymb, amsthm, booktabs, microtype, fancyhdr, xcolor, hyperref), using three passes and a fixed timestamp.

The release manifest gives SHA-256 digests of the tracked files. Run `shasum -a 256 -c MANIFEST.sha256` in an extracted candidate to verify them. [Manifest](MANIFEST.sha256)

## Candidate replay

The December 12–13 candidate checks used GNU Make 3.81, Python 3.9.6 and pynauty 2.8.8.1, and pdfTeX 1.40.22 (TeX Live 2021). `make verify` took about 5 s and `make verify-graphs` about 23 s on one core; the three graph transcripts produced in the drafting workspace were reproduced byte for byte. Two builds of the PDF were byte-identical. A replay from a clean extraction of the candidate commit remains to be run. [Audit ledger](audit/LEDGER.md)

The reading copy `paper/main.pdf` has SHA-256 `f5eb8359414d1da7f0dee753698a8b16428e2c26cd7daa984ea318fec75aba88`.
