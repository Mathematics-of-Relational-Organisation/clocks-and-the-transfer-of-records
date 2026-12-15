PYTHON ?= python3
RUN = $(PYTHON) -B
SHELL = /bin/sh

.PHONY: help check check-files verify lean lean-check audit audit-update statements examples pdf figures index check-index hashes

help:
	@echo 'make check-files    verify the distributed files and proof source hashes'
	@echo 'make check          check files, indexes, examples, build, audit and replay'
	@echo 'make pdf            rebuild figures, PDF and indexes after editing'
	@echo 'make audit-update   rebuild and replace the audit record after review'
	@echo 'make hashes         record the final local files after review'

check-files:
	$(RUN) tools/release.py
	$(RUN) tools/verify.py --sources

check-index:
	$(RUN) tools/index.py
	$(RUN) tools/statements.py --pages

examples:
	$(RUN) examples/checks.py
	@if test -f tools/current.py; then $(RUN) tools/current.py; fi

lean:
	@set -e; deps=$$($(RUN) -c 'import json; print(" ".join(json.load(open("book.json"))["requires"]))'); \
	for dep in $$deps; do (cd "../$$dep/lean" && lake build); done; \
	cd lean && lake build

statements: lean
	$(RUN) tools/statements.py

audit: lean
	$(RUN) tools/verify.py

audit-update: lean
	$(RUN) tools/verify.py --write
	$(RUN) tools/statements.py --write

lean-check: audit statements
verify: lean-check
check: check-files check-index examples lean-check

figures:
	$(RUN) tools/book.py --figures-only

pdf:
	$(RUN) tools/book.py
	$(RUN) tools/index.py --write
	$(RUN) tools/statements.py --pages --write

index:
	$(RUN) tools/index.py --write
	$(RUN) tools/statements.py --pages --write

hashes:
	$(RUN) tools/verify.py --sources
	$(RUN) tools/index.py
	$(RUN) tools/statements.py --pages
	$(RUN) tools/release.py --write
