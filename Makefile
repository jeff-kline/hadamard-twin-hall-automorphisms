.PHONY: verify verify-graphs paper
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

paper:
	@mkdir -p build
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	cp build/main.pdf paper/main.pdf
