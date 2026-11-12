PYTHON ?= python3

.PHONY: verify paper
verify:
	$(PYTHON) code/run_all.py

paper:
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
	cp paper/main.pdf paper/conditional_zhang_yeung.pdf

.PHONY: lean
lean:
	cd lean && lake build --wfail
