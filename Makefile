PYTHON ?= python3

.PHONY: verify paper companion
verify:
	$(PYTHON) code/run_all.py

paper:
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
	cp paper/main.pdf paper/conditional_zhang_yeung.pdf

companion:
	cd notes/extended_results && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
	cp notes/extended_results/main.pdf paper/additional_constructions.pdf

.PHONY: lean
lean:
	cd lean && lake build --wfail
