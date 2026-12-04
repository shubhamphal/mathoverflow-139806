# mathoverflow-139806

Lean 4 / Mathlib formalization resolving MathOverflow question 139806 posed by
Ritwik (*Is there an appropriate weighted Sobolev space to include exponential
map and projection map?*,
[mathoverflow.net/questions/139806](https://mathoverflow.net/questions/139806),
2013).

## Main results

For a measurable, everywhere strictly positive weight `omega : R^2 -> (0, inf)`,
an integer `k >= 0`, and `1 <= p < inf`, let `W^{k,p}(R^2, omega)` denote the
weighted Sobolev space defined as the completion (isometrically, the closure in
the `l^p` jet sum `bigoplus_{|alpha| <= k} L^p(R^2, omega dx dy)`) of the smooth
core `C^{k,p}(R^2, omega)`. Call `(omega, k, p, q)` admissible when the
coordinate projections `(x, y) |-> x, y` and coordinate exponentials
`(x, y) |-> exp x, exp y` belong to `C^{k,p}(R^2, omega)` and partial
differentiation `T(v) = d_x v` extends to a surjective bounded linear operator
`W^{k,p}(R^2, omega) -> W^{k-1,q}(R^2, omega)`. The module
`Mathoverflow139806.lean` proves:

1. **All-order affirmative resolution and exact `L^2` right-inverse norm**
   (`admissibleWeightedSobolev_spikeProductWeight`,
   `productWeight_rightInverse_of_cutoffs`,
   `spikeProductWeight_l2_rightInverse_norm_isLeast`,
   `weightedSobolevSpace_completion_isometryEquiv`,
   `mathoverflow_139806_exists`, `mathoverflow_139806_main`): for every integer
   `k >= 1` and real `1 <= p < inf`, the strictly positive Borel product weight
   `omega_{k p}(x, y) = exp(-x^2) sigma_{k p}(y) <= exp(-(x^2 + y^2))` with
   dense rational zero-like spikes makes `(omega_{k p}, k, p, p)` admissible,
   with `||T|| = 1`, an explicit bounded linear right inverse `R`, and exact
   minimum `L^2` right-inverse norm `sqrt(3 / 2)` for every `k >= 1`.
2. **Local `B_p`, continuous-weight, Gaussian, and weak-space impossibility**
   (`not_admissibleWeightedSobolev_of_localBp`,
   `not_admissibleWeightedSobolev_of_continuous_pos`,
   `not_admissibleWeightedSobolev_gaussian`,
   `not_surjective_weakWeightedSobolev`): no weight satisfying a local
   Kufner-Opic `B_p` condition on any open rectangle (hence no continuous
   positive weight, including `exp(-(x^2 + y^2))`) and no classical
   weak-derivative space `W^{k,p}_{weak}(R^2, omega)` is admissible.
3. **Exact Kufner-Opic criterion and `q`-exponent trichotomy**
   (`hasVanishingDerivativeCutoffs_one_of_lintegral_top`,
   `productWeight_admissible_iff`, `productWeight_exponent_trichotomy`,
   `admissibleWeightedSobolev_spikeProductWeight_iff_eq`): for `k = 1`,
   `1 < p < inf`, and `omega(x, y) = exp(-x^2) sigma(y)` with finite coordinate
   and exponential moments, admissibility holds iff
   `int_a^b sigma(y)^{-1/(p-1)} dy = +inf` on every nonempty `(a, b)`, and
   across all `k >= 1` and `1 <= p, q < inf`, `(omega_{k p}, k, p, q)` is
   admissible iff `q = p`.
4. **Sharp two-sided super-exponential Hardy inequalities**
   (`integrable_exp_expPowerWeight_iff`, `hardy_expPower_l1_isLeast`,
   `hardy_gaussian_l1_isLeast`, `hardy_laplace_l1_isLeast`,
   `hardy_gaussian_l2_remainder_Ioi`, `hardy_gaussian_l2_isLeast`,
   `hardy_gaussian_l2_equality_iff`, `hardy_expPower_lp_mem`,
   `hardy_laplace_lp_isLeast`, `hardy_expPower_lp_nonempty_iff`): exact
   exponential membership threshold `alpha > 1`, Hardy threshold `alpha >= 1`,
   exact `L^1` constant `Gamma(1 + 1 / alpha)`, exact `L^p` Laplace constant
   `p`, and exact `L^2` Gaussian constant `1 / sqrt 2` with full extremizer
   classification for `exp(-|x|^alpha)`.
5. **Regular anisotropic Gaussian Sobolev spaces**
   (`anisotropicGaussian_weakDerivatives`,
   `anisotropicGaussian_surjective_and_split`,
   `anisotropicGaussian_l2_rightInverse_norm_isLeast`): on
   `W^{(1, m), p}(R^2, exp(-(x^2 + y^2)))` for all `m >= 0` and `1 <= p < inf`,
   genuine distributional weak derivatives hold and `d_x` onto
   `W^{(0, m), p}(R^2, exp(-(x^2 + y^2)))` is surjective of norm `1` with
   complemented kernel and exact minimum `L^2` right-inverse norm
   `sqrt(3 / 2)`.

## Repository layout

- `Mathoverflow139806.lean` - self-contained definitions and proofs in namespace
  `Mathoverflow139806` (no `sorry`, standard Lean axioms only).
- `Challenge.lean` and `Solution.lean` - statement/solution pair with
  `comparator.json` for kernel-level verification via `comparator`.
- `paper/mathoverflow_139806.tex` and `paper/mathoverflow_139806.pdf` -
  mathematical exposition.
- `formalization.yaml` - Palomar metadata (`v0.4`).

## Building

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
