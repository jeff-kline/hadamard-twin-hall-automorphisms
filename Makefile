.PHONY: verify verify-graphs verify-inputs verify-784 paper lean
PYTHON ?= python3
PDFLATEX ?= pdflatex
export SOURCE_DATE_EPOCH = 1797163200
export FORCE_SOURCE_DATE = 1
export TZ = UTC

# About 5 seconds on one core; standard library only.
verify:
	@mkdir -p build
	@{ $(PYTHON) code/test_prime_hadamard.py; $(PYTHON) code/verify-127.py; \
	   $(PYTHON) code/verify-regular-groups.py; \
	   $(PYTHON) code/prime_hadamard.py 7 0,1,3 1,2,4; \
	   $(PYTHON) code/prime_hadamard.py 127 @code/examples/A.txt @code/examples/B.txt; } > build/verification.txt
	@cat build/verification.txt
	@diff -u code/checks/expected.txt build/verification.txt
	@echo 'Verification transcript MATCH'

# About 25 seconds on one core; needs pynauty 2.8.8.1.
verify-graphs:
	@mkdir -p build
	@$(PYTHON) code/test_prime_hadamard.py --graphs > build/prime-graphs.txt
	@diff -u code/checks/prime-graphs.txt build/prime-graphs.txt
	@echo 'prime-graphs MATCH'
	@$(PYTHON) code/verify-127.py --graphs > build/127-graphs.txt
	@diff -u code/checks/127-graphs.txt build/127-graphs.txt
	@echo '127-graphs MATCH'
	@$(PYTHON) code/verify-regular-groups.py --graphs > build/regular-graphs.txt
	@diff -u code/checks/regular-graphs.txt build/regular-graphs.txt
	@echo 'regular-graphs MATCH'

# About 75 seconds on one core; needs pynauty 2.8.8.1. Uniqueness of the
# inputs used for s <= 12 in Theorem 1.
verify-inputs:
	@mkdir -p build
	@$(PYTHON) code/verify-small-inputs.py > build/small-inputs.txt
	@diff -u code/checks/small-inputs.txt build/small-inputs.txt
	@echo 'small-inputs MATCH'

# A few seconds; needs pynauty 2.8.8.1 and network access. Downloads
# Brendan McKay's two catalogue files (not redistributed here) and checks
# their SHA-256 values before counting the matrices of order 784.
CATALOGUE = https://users.cecs.anu.edu.au/~bdm/data
verify-784:
	@mkdir -p build/catalogues
	@curl -fsSL $(CATALOGUE)/sr291467.g6 -o build/catalogues/sr291467.g6
	@curl -fsSL $(CATALOGUE)/drtourn27.txt -o build/catalogues/drtourn27.txt
	@$(PYTHON) code/verify-784.py build/catalogues/sr291467.g6 build/catalogues/drtourn27.txt > build/784.txt
	@diff -u code/checks/784.txt build/784.txt
	@echo '784 MATCH'

paper:
	@mkdir -p build
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	cp build/main.pdf paper/main.pdf

# Lean formalization (needs elan); the workflow .github/workflows/lean.yml runs the same build.
lean:
	cd lean && lake exe cache get && lake build TwinHad && lake env lean TwinHadAudit.lean
