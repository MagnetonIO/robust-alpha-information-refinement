# Robust Alpha under Information Refinement

Matthew Long  
The YonedaAI Collaboration, YonedaAI Research Collective  
Chicago, Illinois, USA  
matthew@yonedalabs.ai  
https://yonedalabs.ai

## Rebuild the paper

In the paper directory use a standard TeX Live installation with pdfLaTeX.

    cd paper
    pdflatex -halt-on-error Robust_Alpha.tex
    pdflatex -halt-on-error Robust_Alpha.tex

The TeX file is self-contained. The references are inline and both diagrams
are drawn by TikZ. Only the TeX file in the paper directory is needed as
manuscript source. No external graphics or bibliography database are required.

## Check the proofs

From the project root, with Elan installed and access to GitHub and the
mathlib cache, run the following commands. Initial setup downloads the toolchain,
mathlib and its dependencies. Allow several GB of disk space.

    cd lean
    lake update
    lake exe cache get
    lake build
    lake env lean -DwarningAsError=true MarketAlpha.lean
    lake env lean Audit.lean > local-axioms.txt
    diff -u axioms.txt local-axioms.txt

The Lean toolchain and the mathlib requirement both use v4.22.0. The check
here used the Lean 4.22.0 Linux compiler and matching mathlib release sources,
the revision list in mathlib's manifest and the mathlib binary cache. The
compiler checked MarketAlpha.lean with warnings as errors. The audit imported
the resulting module. A second check in a Lake environment used local dependency
paths. The shipped configuration uses the public mathlib Git tag so it can
be rebuilt without the original local paths.

The audit lists every theorem and lemma defined in MarketAlpha.lean. All 33
were checked. Only propext, Classical.choice and Quot.sound appear as axiom
dependencies. There are no proof placeholders. The .olean files are build
products and are deliberately excluded.

## Guide

- The local guarantee and the closed convex hull are handled by levels_hull,
  supporting_minimizer, unit_witness, robust_value and positive_iff.
- history_obstruction establishes the precise opposite-means limitation.
- global_iff_local and global_value assemble one signal-admissible policy.
- guaranteeFunctor, refinement_iff and diagram_iff cover partitions and
  comparison by signed one-asset tests, including natural transformations.
- menu_iff covers compression into a specified set of messages.
- expanded_levels and expanded_value treat norm-bounded mean errors.
- example_coarse, example_fine and example_with_error give the two-state
  example at 0, 9 and 5 basis points, with effective cost 7 in the last case.

The formal results are mathematical. They do not identify real market means,
provide a calibrated trading system or establish a realized profit. The
triangle diagram and fixed signal-acquisition cost comparison are worked
derivations in the manuscript. Appendix A identifies the formal scope.
