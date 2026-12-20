# Lean 4 formalization: distinct partial sums of a random ordering of a finite abelian group

Machine-checked proofs of every theorem, lemma and remark in the paper.

Requirements: elan (Lean version manager). The toolchain (`leanprover/lean4:v4.38.0-rc2`) and the
Mathlib revision are pinned in `lean-toolchain` and `lake-manifest.json`.

    lake exe cache get      # download prebuilt Mathlib
    lake build              # build the development
    lake env lean LevConjecture/Audit.lean   # print the axioms of every headline result

Every result should depend only on `propext`, `Classical.choice` and `Quot.sound`.

Files:
- `LevConjecture/Lemma1Full.lean` — Sections 2–10 of the paper: Lemmas 1–4, Theorems 1 and 2, the remarks.
- `LevConjecture/Variance.lean`, `LevConjecture/Variance2.lean` — Theorem 3 (the variance).
- `LevConjecture/Statement.lean` — the specification: the problem's definitions and the headline theorems. Read this file to check what is proved.
- `LevConjecture/Audit.lean` — axiom audit of the 40 results named in the paper's Section 12 table.
- `LevConjecture.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — build files (Lean v4.38.0-rc2, Mathlib commit 3b556f81).

The headline statements are in `LevConjecture/Statement.lean`, namespace `LevConjecture.Statement`:
`lev_conjecture`, `main_theorem`, `second_order`, `variance`.
