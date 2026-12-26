# All targets run offline in this directory.
SHELL := /bin/bash
.SHELLFLAGS := -eu -o pipefail -c
PYTHON ?= python3
export PYTHONDONTWRITEBYTECODE := 1
export PYTHONHASHSEED := 0
export OPENBLAS_NUM_THREADS := 1
export OMP_NUM_THREADS := 1
export MKL_NUM_THREADS := 1
export NUMEXPR_NUM_THREADS := 1
export TMPDIR := $(CURDIR)/build/tmp
export SOURCE_DATE_EPOCH := 1798243200
export FORCE_SOURCE_DATE := 1
export TZ := UTC

.PHONY: all paper verify checks package hashes check-archive
all: verify

paper:
	mkdir -p build/tmp build/tex
	for pass in 1 2 3; do \
	  pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode \
	    -output-directory=build/tex main.tex >build/tex/compile-$$pass.log 2>&1 || \
	    { tail -65 build/tex/compile-$$pass.log; exit 1; }; \
	done
	cp build/tex/main.pdf main.pdf

PROGRAMS := criterion prefix quadratic examples_check checks
REPORTS := $(addsuffix .txt,$(PROGRAMS)) certificates.json artifacts.txt
.NOTPARALLEL:

checks:
	mkdir -p build/tmp
	for program in $(PROGRAMS); do \
	  $(PYTHON) code/$$program.py >build/$$program.txt || \
	    { cat build/$$program.txt; exit 1; }; \
	  cat build/$$program.txt; \
	done

verify: paper checks
	$(PYTHON) code/artifacts.py >build/artifacts.txt
	cat build/artifacts.txt
	for report in $(REPORTS); do \
	  cmp build/$$report results/$$report; \
	done
	@echo "All $(words $(REPORTS)) reports agree with the reference files."

package: verify
	$(PYTHON) code/package.py create

hashes:
	sha256sum -c SOURCE.sha256

check-archive:
	mkdir -p build/tmp
	$(PYTHON) code/package.py rebuild
