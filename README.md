# Lean 4 formalization: distinct partial sums of a random ordering of a finite abelian group

![Build](https://github.com/andreibrash/lev-conjecture/actions/workflows/lean_action_ci.yml/badge.svg)

By Andrei Brasoveanu (independent researcher, abrasoveanu@protonmail.com).

Companion code for the paper *Distinct partial sums of a random ordering of a finite abelian group: a proof of Lev's conjecture* [arXiv:2612.33393](https://arxiv.org/abs/2612.33393).

Machine-checked proofs of every theorem, lemma and remark in the paper.

## Building

Requirements: elan (Lean version manager). The toolchain (`leanprover/lean4:v4.38.0-rc2`) and the Mathlib revision are pinned in `lean-toolchain` and `lake-manifest.json`.

    lake exe cache get      # download prebuilt Mathlib
    lake build              # build the development
    lake env lean LevConjecture/Audit.lean   # print the axioms of all 40 results in the paper's table

Every result should depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Files

- `LevConjecture/Statement.lean`: the specification, meaning the problem's definitions and the headline theorems. Read this file to check what is proved.
- `LevConjecture/Lemma1Full.lean`: Sections 2–10 of the paper, covering Lemmas 1–4, Theorems 1 and 2, and the remarks.
- `LevConjecture/Variance.lean`, `LevConjecture/Variance2.lean`: Theorem 3 (the variance).
- `LevConjecture/Audit.lean`: axiom audit of the 40 results named in the paper's Section 12 table.
- `LevConjecture.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: build files (Lean v4.38.0-rc2, Mathlib commit 3b556f81).

The headline statements are in `LevConjecture/Statement.lean`, namespace `LevConjecture.Statement`: `lev_conjecture`, `main_theorem`, `second_order`, `variance`.

## Acknowledgments

The proofs, this Lean formalization and the paper were developed with substantial assistance from Claude, an AI system made by Anthropic. The author checked the results and takes full responsibility for them. Every result listed above is machine-checked by Lean; `Audit.lean` confirms that each depends only on Lean's standard axioms.

## License

Apache License 2.0; see `LICENSE`.
