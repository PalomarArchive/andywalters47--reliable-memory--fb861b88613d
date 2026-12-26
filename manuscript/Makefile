# LEAN is the folder of the Lean release (the one with lakefile.toml).
LEAN ?= ..

main.pdf: $(wildcard *.tex)
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

# Does every Lean name cited in the text exist in the release?
names:
	python3 names.py $(LEAN)

clean:
	latexmk -C

.PHONY: names clean
