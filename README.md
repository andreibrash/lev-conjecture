# Lean 4 formalization: distinct partial sums of a random ordering of a finite abelian group

![Build](https://github.com/andreibrash/lev-conjecture/actions/workflows/lean_action_ci.yml/badge.svg)

By Andrei Brasoveanu (independent researcher, abrasoveanu@protonmail.com).

Let G be a finite abelian group of order n, take a uniformly random ordering of its elements, and let N be the
number of distinct partial sums. This repository contains machine-checked proofs, in Lean 4 with Mathlib, of every
theorem, lemma and proposition in two papers:

1. *Distinct partial sums of a random ordering of a finite abelian group: a proof of Lev's conjecture*,
   [arXiv:2612.33393](https://arxiv.org/abs/2612.33393): E N = n(1 − (1 − 1/n)^n) + O(log n), the second-order
   term, and Var N = (e^{-1} − 2e^{-2}) n + O(log² n).
2. *A central limit theorem for the number of distinct partial sums of a random ordering of a finite abelian group*,
   [arXiv:2612.43290](https://arxiv.org/abs/2612.43290):
   (N − c(n))/√n converges in distribution to N(0, e^{-1} − 2e^{-2}); a rate for the characteristic function and
   in Kolmogorov distance; CLTs for the first m partial sums and convergence of the finite-dimensional
   distributions of the process.

## Releases

| Tag | Contents |
|---|---|
| `v1` (also `lev-v1`) | Paper 1 (the version cited in its submission) |
| `clt-v1` | Papers 1 and 2, first version of the CLT formalization. |
| `clt-v1.1` | Papers 1 and 2, with a stronger rate of convergence for paper 2. |
| `clt-v1.2` | Papers 1 and 2, with the rate improved again (Theorem 2 and Corollary 2 of paper 2). Same Lean and build files as the arXiv ancillary files of paper 2. The paper 1 files are unchanged from `v1`. |

## Building

Requirements: elan (Lean version manager). The toolchain (`leanprover/lean4:v4.38.0-rc2`) and the Mathlib revision
(commit `3b556f81`) are pinned in `lean-toolchain` and `lake-manifest.json`.

    lake exe cache get                          # download prebuilt Mathlib
    lake build                                  # build both developments
    lake env lean LevConjecture/Audit.lean      # axioms of the 40 results of paper 1
    lake env lean LevConjecture/CLT/Audit.lean  # axioms of the 104 results of paper 2

Every result should depend only on `propext`, `Classical.choice` and `Quot.sound`. The GitHub Actions workflow
(badge above) runs exactly these commands on every push and fails unless all 144 results pass.

## Files

Paper 1:
- `LevConjecture/Statement.lean`: the specification (definitions and headline theorems `lev_conjecture`,
  `main_theorem`, `second_order`, `variance`). Read this file to check what is proved.
- `LevConjecture/Lemma1Full.lean`, `Variance.lean`, `Variance2.lean`: the proofs.
- `LevConjecture/Audit.lean`: axiom audit of the 40 results in the paper's Lean table.

Paper 2 (namespace `LevConjecture.CLT` unless stated):
- `MartingaleCLT/`: a standalone quantitative martingale central limit theorem on finite probability spaces
  (depends only on Mathlib).
- `LevConjecture/CLT/`: the decomposition N − c(n) = M + B, the martingale part, and the reduction to a covariance
  estimate; `Statement.lean`; Corollary 1 (`Uniform.lean`, `clt_uniform`) and Corollary 2 (`Kolmogorov.lean`,
  `clt_kolmogorov`, `clt_kolmogorov_std`); `Audit.lean`, the axiom audit of the 104 results in the paper's table.
- `LevConjecture/CLT/TwoTime/`: the covariance estimate; `Final.lean` contains Theorem 1, `clt`.
- `LevConjecture/CLT/Rate/`: Theorem 2, `clt_rate`.
- `LevConjecture/CLT/Esseen/`: Esseen's smoothing inequality with Gaussian smoothing (namespace `Esseen`, depends
  only on Mathlib).
- `LevConjecture/Prefix/`, `LevConjecture/CLT/Prefix/`: the first m steps; Theorem 3 (`clt_prefix`) and Theorem 4
  (`clt_joint`).
- `simulations/`: Python code for the numerical experiments of paper 2, with all random seeds (not used in any proof).

Build files: `LevConjecture.lean`, `MartingaleCLT.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`.

## Acknowledgments

The proofs, this Lean formalization and the papers were developed with substantial assistance from Claude, an AI
system made by Anthropic. The author checked the results and takes full responsibility for them. Every result listed
above is machine-checked by Lean; the audit files confirm that each depends only on Lean's standard axioms.

## License

Apache License 2.0; see `LICENSE`.
