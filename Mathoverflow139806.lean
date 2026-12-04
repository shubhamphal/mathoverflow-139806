module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace Mathoverflow139806
open MeasureTheory Metric Set Filter Function Real
open Finset (range card_range card_fin card_univ sum_congr sum_le_sum mul_sum
  sum_mul sum_nonneg abs_sum_le_sum_abs sum_range_succ sum_range_succ' sum_eq_single
  sum_eq_zero sum_pair sum_singleton sum_add_distrib sum_insert single_le_sum
  sum_le_card_nsmul sum_const)
open ENNReal (ofReal ofReal_pos ofReal_ne_top ofReal_lt_top ofReal_le_ofReal ofReal_mul
  ofReal_rpow_of_nonneg ofReal_zero ofReal_one ofReal_toReal toReal_ofReal toReal_rpow
  toReal_mul toReal_nonneg toReal_le_toReal mul_lt_top mul_ne_top rpow_lt_top_of_nonneg
  lintegral_mul_le_Lp_mul_Lq)
open intervalIntegral (integral_of_le integral_of_ge integral_eq_sub_of_hasDerivAt
  integral_add_adjacent_intervals integral_symm integral_comp_mul_left
  norm_integral_le_of_norm_le_const continuousOn_primitive_interval')
open scoped ENNReal NNReal
/-- Partial derivative `∂_x v(x, y)` with respect to the first coordinate. -/
noncomputable def partialX (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun x : ℝ => v (x, z.2)) z.1
/-- Partial derivative `∂_y v(x, y)` with respect to the second coordinate. -/
noncomputable def partialY (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun y : ℝ => v (z.1, y)) z.2
/-- Mixed partial derivative `∂_y^b (∂_x^a v)` indexed by `α = (a, b) ∈ ℕ × ℕ`. -/
noncomputable def mixedPartial (α : ℕ × ℕ) (v : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := partialY^[α.2]
    (partialX^[α.1] v)
/-- Weighted Lebesgue measure `ω(x, y) dμ` on `ℝ²`. -/
noncomputable def weightMeasure (ω : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) := volume.withDensity (fun z =>
    ofReal (ω z))
/-- Multi-indices `α = (α₁, α₂)` of total order `|α| = α₁ + α₂ ≤ k`. -/
abbrev MultiIndex (k : ℕ) : Type := {α : Fin (k + 1) × Fin (k + 1) // (α.1 : ℕ) + (α.2 : ℕ) ≤ k}
/-- The smooth core `C^{k,p}(ℝ², ω)` of `k`-times continuously differentiable functions. -/
def InSmoothSobolevCore (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) (v : ℝ × ℝ → ℝ) : Prop := ContDiff ℝ k v
    ∧ ∀ α : MultiIndex k, MemLp (mixedPartial (α.1.1, α.1.2) v) p (weightMeasure ω)
/-- Ambient `ℓ^p` jet space `⨁_{|α| ≤ k} L^p(ℝ², ω)` carrying the weighted Sobolev `p`-norm. -/
abbrev SobolevJet (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) : Type := WithLp p (MultiIndex k → Lp ℝ p
    (weightMeasure ω))
/-- Isometric jet embedding of a smooth-core function `v ∈ C^{k,p}(ℝ², ω)`. -/
noncomputable def jetOfSmooth {ω : ℝ × ℝ → ℝ} {k : ℕ} {p : ℝ≥0∞} (v : ℝ × ℝ → ℝ) (hv :
    InSmoothSobolevCore ω k p v) : SobolevJet ω k p :=
  WithLp.toLp p fun α : MultiIndex k => (hv.2 α).toLp (mixedPartial (α.1.1, α.1.2) v)
/-- Image of the smooth core `C^{k,p}(ℝ², ω)` inside `SobolevJet ω k p`. -/
def smoothJetRange (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) : Set (SobolevJet ω k p) := {u | ∃ (v : ℝ × ℝ
    → ℝ) (hv : InSmoothSobolevCore ω k p v), u = jetOfSmooth v hv}
/-- The weighted Sobolev space `W^{k,p}(ℝ², ω)`, defined as the completion (closure. -/
noncomputable def weightedSobolevSpace (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule
    ℝ (SobolevJet ω k p) :=
  (Submodule.span ℝ (smoothJetRange ω k p)).topologicalClosure
/-- A bounded linear operator `T : W^{k,p}(ℝ², ω) →L[ℝ] W^{k-1,q}(ℝ², ω)` represents `∂_x`. -/
def ExtendsPartialX (ω : ℝ × ℝ → ℝ) (k : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (T :
    weightedSobolevSpace ω k p →L[ℝ] weightedSobolevSpace ω (k - 1) q) : Prop :=
  ∀ (v : ℝ × ℝ → ℝ) (hv : InSmoothSobolevCore ω k p v) (u : weightedSobolevSpace ω k p), (u :
    SobolevJet ω k p) = jetOfSmooth v hv → ∃ htv : InSmoothSobolevCore ω (k - 1) q (partialX v), (T
    u : SobolevJet ω (k - 1) q) = jetOfSmooth (partialX v) htv
/-- Simultaneous validity of conditions (1), (2), and (3) for `(ω, k, p, q)`. -/
def AdmissibleWeightedSobolev (ω : ℝ × ℝ → ℝ) (k : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Prop :=
  InSmoothSobolevCore ω k p (fun z => z.1) ∧ InSmoothSobolevCore ω k p (fun z => rexp z.1) ∧
    InSmoothSobolevCore ω k p (fun z => z.2) ∧ InSmoothSobolevCore ω k p (fun z => rexp z.2) ∧ ∃ T :
    weightedSobolevSpace ω k p →L[ℝ] weightedSobolevSpace ω (k - 1) q, ExtendsPartialX ω k p q T ∧
    Surjective T
/-- The standard isotropic Gaussian weight `ω(x, y) = exp(-(x² + y²))` on `ℝ²`. -/
noncomputable def gaussianWeight (z : ℝ × ℝ) : ℝ := rexp (-(z.1 ^ 2 + z.2 ^ 2))
private lemma gaussianWeight_pos (z : ℝ × ℝ) : 0 < gaussianWeight z := exp_pos _
/-- Product weight `ω(x, y) = exp(-x²) σ(y)` on `ℝ²` with horizontal Gaussian factor. -/
noncomputable def productWeight (σ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := rexp (-z.1 ^ 2) * σ z.2
/-- Weighted 1D Lebesgue measure `ρ(x) dx` on `ℝ`. -/
noncomputable def weightMeasure1D (ρ : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun x => ofReal (ρ
    x))
private lemma mixedPartial_zero (v : ℝ × ℝ → ℝ) : mixedPartial (0, 0) v = v := rfl
private lemma mixedPartial_one_zero (v : ℝ × ℝ → ℝ) : mixedPartial (1, 0) v = partialX v := rfl
private lemma mixedPartial_zero_one (v : ℝ × ℝ → ℝ) : mixedPartial (0, 1) v = partialY v := rfl
private lemma mixedPartial_partialX (a b : ℕ) (v : ℝ × ℝ → ℝ) :
    mixedPartial (a, b) (partialX v) = mixedPartial (a + 1, b) v := by
  simp only [mixedPartial, iterate_succ_apply]
private lemma partialX_eq_fderiv {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v) (z : ℝ × ℝ) :
    partialX v z = fderiv ℝ v z (1, 0) := by
  have h1 : HasDerivAt (fun x : ℝ => (x, z.2)) (1, (0 : ℝ)) z.1 := (hasDerivAt_id z.1).prodMk
    (hasDerivAt_const z.1 z.2)
  exact ((hv z).hasFDerivAt.comp_hasDerivAt z.1 h1).deriv
private lemma partialY_eq_fderiv {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v) (z : ℝ × ℝ) :
    partialY v z = fderiv ℝ v z (0, 1) := by
  have h1 : HasDerivAt (fun y : ℝ => (z.1, y)) ((0 : ℝ), 1) z.2 := (hasDerivAt_const z.2 z.1).prodMk
    (hasDerivAt_id z.2)
  exact ((hv z).hasFDerivAt.comp_hasDerivAt z.2 h1).deriv
private lemma contDiff_partialX {m : ℕ} {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (m + 1 : ℕ) v) :
    ContDiff ℝ m (partialX v) := by
  have hd : Differentiable ℝ v := hv.differentiable (by simp)
  have heq : partialX v = fun z => fderiv ℝ v z (1, 0) := funext (partialX_eq_fderiv hd); rw [heq]
  exact (hv.fderiv_right (by norm_cast)).clm_apply contDiff_const
private lemma contDiff_partialY {m : ℕ} {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (m + 1 : ℕ) v) :
    ContDiff ℝ m (partialY v) := by
  have hd : Differentiable ℝ v := hv.differentiable (by simp)
  have heq : partialY v = fun z => fderiv ℝ v z (0, 1) := funext (partialY_eq_fderiv hd); rw [heq]
  exact (hv.fderiv_right (by norm_cast)).clm_apply contDiff_const
private lemma contDiff_partialX_infty {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) : ContDiff ℝ (⊤ :
    ℕ∞) (partialX v) :=
  contDiff_infty.mpr fun _ => contDiff_partialX (hv.of_le (WithTop.coe_le_coe.mpr le_top))
private lemma contDiff_partialY_infty {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) : ContDiff ℝ (⊤ :
    ℕ∞) (partialY v) :=
  contDiff_infty.mpr fun _ => contDiff_partialY (hv.of_le (WithTop.coe_le_coe.mpr le_top))
private lemma contDiff_iterate_partialX : ∀ (a m : ℕ) {v : ℝ × ℝ → ℝ}, ContDiff ℝ (m + a : ℕ) v →
    ContDiff ℝ m (partialX^[a] v)
  | 0, m, _, hv => by simpa using hv
  | a + 1, m, _, hv => by
    rw [iterate_succ_apply']; refine contDiff_partialX (contDiff_iterate_partialX a (m + 1) ?_)
    convert hv using 2; omega
private lemma contDiff_iterate_partialY : ∀ (b m : ℕ) {v : ℝ × ℝ → ℝ}, ContDiff ℝ (m + b : ℕ) v →
    ContDiff ℝ m (partialY^[b] v)
  | 0, m, _, hv => by simpa using hv
  | b + 1, m, _, hv => by
    rw [iterate_succ_apply']; refine contDiff_partialY (contDiff_iterate_partialY b (m + 1) ?_)
    convert hv using 2; omega
private lemma contDiff_mixedPartial {k a b : ℕ} {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ k v) (hab : a + b ≤
    k) :
    ContDiff ℝ (k - (a + b) : ℕ) (mixedPartial (a, b) v) := by
  refine contDiff_iterate_partialY b (k - (a + b)) ?_
  refine contDiff_iterate_partialX a (k - (a + b) + b) ?_; convert hv using 2; omega
private lemma contDiff_mixedPartial_infty (a b : ℕ) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (mixedPartial (a, b) v) :=
  contDiff_infty.mpr fun m => by
    have h := contDiff_mixedPartial (k := m + (a + b)) (hv.of_le (WithTop.coe_le_coe.mpr le_top))
      (Nat.le_add_left _ _)
    rwa [Nat.add_sub_cancel] at h
private lemma continuous_mixedPartial {k a b : ℕ} {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ k v) (hab : a + b
    ≤ k) : Continuous (mixedPartial (a, b) v) :=
  (contDiff_mixedPartial hv hab).continuous
private lemma partialX_partialY_comm {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (2 : ℕ) v) :
    partialX (partialY v) = partialY (partialX v) := by
  ext z; have hd : Differentiable ℝ v := hv.differentiable (by simp)
  have hpx : partialX v = fun w => fderiv ℝ v w (1, 0) := funext (partialX_eq_fderiv hd)
  have hpy : partialY v = fun w => fderiv ℝ v w (0, 1) := funext (partialY_eq_fderiv hd)
  have hfd : ContDiff ℝ (1 : ℕ) (fderiv ℝ v) := hv.fderiv_right (m := 1) (by norm_cast)
  have hdfd : Differentiable ℝ (fderiv ℝ v) := hfd.differentiable (by simp)
  have h1 : partialX (partialY v) z = (fderiv ℝ (fderiv ℝ v) z (1, 0)) (0, 1) := by
    rw [partialX_eq_fderiv ((contDiff_partialY hv).differentiable (by simp)), hpy]
    have hh := ((hdfd z).hasFDerivAt.clm_apply (hasFDerivAt_const (0, (1 : ℝ)) z)).fderiv
    change fderiv ℝ (fun w => fderiv ℝ v w (0, 1)) z (1, 0) = _; rw [hh]; simp
  have h2 : partialY (partialX v) z = (fderiv ℝ (fderiv ℝ v) z (0, 1)) (1, 0) := by
    rw [partialY_eq_fderiv ((contDiff_partialX hv).differentiable (by simp)), hpx]
    have hh := ((hdfd z).hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), 0) z)).fderiv
    change fderiv ℝ (fun w => fderiv ℝ v w (1, 0)) z (0, 1) = _; rw [hh]; simp
  rw [h1, h2]; exact (hv.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp)).eq (1, 0) (0, 1)
private lemma partialX_add {u v : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    partialX (u + v) = partialX u + partialX v := by
  ext z; simp [partialX_eq_fderiv hu, partialX_eq_fderiv hv, partialX_eq_fderiv (hu.add hv),
    fderiv_add (hu z) (hv z)]
private lemma partialY_add {u v : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    partialY (u + v) = partialY u + partialY v := by
  ext z; simp [partialY_eq_fderiv hu, partialY_eq_fderiv hv, partialY_eq_fderiv (hu.add hv),
    fderiv_add (hu z) (hv z)]
private lemma partialX_const_smul (c : ℝ) (v : ℝ × ℝ → ℝ) : partialX (c • v) = c • partialX v := by
  ext z; change deriv (fun x => c * v (x, z.2)) z.1 = c * deriv (fun x => v (x, z.2)) z.1
  rw [deriv_const_mul_field]
private lemma partialY_const_smul (c : ℝ) (v : ℝ × ℝ → ℝ) : partialY (c • v) = c • partialY v := by
  ext z; change deriv (fun y => c * v (z.1, y)) z.2 = c * deriv (fun y => v (z.1, y)) z.2
  rw [deriv_const_mul_field]
private lemma mixedPartial_add {k a b : ℕ} {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ k u) (hv : ContDiff ℝ
    k v) (hab : a + b ≤ k) :
    mixedPartial (a, b) (u + v) = mixedPartial (a, b) u + mixedPartial (a, b) v := by
  have hx : ∀ (n m : ℕ) {f g : ℝ × ℝ → ℝ}, ContDiff ℝ (m + n : ℕ) f →
      ContDiff ℝ (m + n : ℕ) g → partialX^[n] (f + g) = partialX^[n] f + partialX^[n] g := by
    intro n; induction n with
    | zero => intro _ _ _ _ _; rfl
    | succ n ih =>
      intro m f g hf hg; have hf' : ContDiff ℝ ((m + 1) + n : ℕ) f := by convert hf using 2; omega
      have hg' : ContDiff ℝ ((m + 1) + n : ℕ) g := by convert hg using 2; omega
      simp only [iterate_succ_apply', ih (m + 1) hf' hg']
      exact partialX_add ((contDiff_iterate_partialX n (m + 1) hf').differentiable (by simp))
        ((contDiff_iterate_partialX n (m + 1) hg').differentiable (by simp))
  have hy : ∀ (n m : ℕ) {f g : ℝ × ℝ → ℝ}, ContDiff ℝ (m + n : ℕ) f →
      ContDiff ℝ (m + n : ℕ) g → partialY^[n] (f + g) = partialY^[n] f + partialY^[n] g := by
    intro n; induction n with
    | zero => intro _ _ _ _ _; rfl
    | succ n ih =>
      intro m f g hf hg; have hf' : ContDiff ℝ ((m + 1) + n : ℕ) f := by convert hf using 2; omega
      have hg' : ContDiff ℝ ((m + 1) + n : ℕ) g := by convert hg using 2; omega
      simp only [iterate_succ_apply', ih (m + 1) hf' hg']
      exact partialY_add ((contDiff_iterate_partialY n (m + 1) hf').differentiable (by simp))
        ((contDiff_iterate_partialY n (m + 1) hg').differentiable (by simp))
  have hu1 : ContDiff ℝ ((k - (a + b) + b) + a : ℕ) u := by convert hu using 2; omega
  have hv1 : ContDiff ℝ ((k - (a + b) + b) + a : ℕ) v := by convert hv using 2; omega
  simp only [mixedPartial, hx a (k - (a + b) + b) hu1 hv1]
  exact hy b (k - (a + b)) (contDiff_iterate_partialX a _ hu1) (contDiff_iterate_partialX a _ hv1)
private lemma mixedPartial_const_smul (a b : ℕ) (c : ℝ) (v : ℝ × ℝ → ℝ) :
    mixedPartial (a, b) (c • v) = c • mixedPartial (a, b) v := by
  have hx : ∀ n (f : ℝ × ℝ → ℝ), partialX^[n] (c • f) = c • partialX^[n] f := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro f; simp only [iterate_succ_apply', ih, partialX_const_smul]
  have hy : ∀ n (f : ℝ × ℝ → ℝ), partialY^[n] (c • f) = c • partialY^[n] f := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro f; simp only [iterate_succ_apply', ih, partialY_const_smul]
  simp only [mixedPartial, hx, hy]
private lemma mixedPartial_zero_fun (a b : ℕ) : mixedPartial (a, b) (0 : ℝ × ℝ → ℝ) = 0 := by
  simpa using mixedPartial_const_smul a b 0 (0 : ℝ × ℝ → ℝ)
private lemma mixedPartial_tensor (a b : ℕ) (f g : ℝ → ℝ) : mixedPartial (a, b) (fun z : ℝ × ℝ => f
    z.1 * g z.2) = fun z : ℝ × ℝ => deriv^[a] f z.1 * deriv^[b] g z.2 := by
  have hx : ∀ n, partialX^[n] (fun z : ℝ × ℝ => f z.1 * g z.2) =
      fun z : ℝ × ℝ => deriv^[n] f z.1 * g z.2 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      ext z; simp only [iterate_succ_apply', ih, partialX, deriv_mul_const_field]
  have hy : ∀ (h : ℝ → ℝ) n, partialY^[n] (fun z : ℝ × ℝ => h z.1 * g z.2) =
      fun z : ℝ × ℝ => h z.1 * deriv^[n] g z.2 := by
    intro h n; induction n with
    | zero => rfl
    | succ n ih =>
      ext z; simp only [iterate_succ_apply', ih, partialY, deriv_const_mul_field]
  simp only [mixedPartial, hx, hy]
private lemma iterate_deriv_mul : ∀ (n : ℕ) {f g : ℝ → ℝ}, ContDiff ℝ n f → ContDiff ℝ n g →
    deriv^[n] (f * g) = ∑ r ∈ range (n + 1), (n.choose r : ℝ) • (deriv^[n - r] f * deriv^[r] g)
  | 0, _, _, _, _ => by simp
  | n + 1, f, g, hf, hg => by
    have hfn : ContDiff ℝ n f := hf.of_le (by norm_cast; omega)
    have hgn : ContDiff ℝ n g := hg.of_le (by norm_cast; omega)
    have hcd : ∀ {h : ℝ → ℝ} (j : ℕ), j ≤ n → ContDiff ℝ (n + 1 : ℕ) h →
        Differentiable ℝ (deriv^[j] h) := by
      intro h j hj hh
      have hiter : ∀ (i m : ℕ), ContDiff ℝ (m + i : ℕ) h → ContDiff ℝ m (deriv^[i] h) := by
        intro i; induction i with
        | zero => intro _ h0; simpa using h0
        | succ i ih =>
          intro m h0; rw [iterate_succ_apply']
          exact (ih (m + 1) (by convert h0 using 2; omega)).deriv'
      refine (hiter j (n + 1 - j) ?_).differentiable (by norm_cast; omega)
      convert hh using 2; omega
    rw [iterate_succ_apply', iterate_deriv_mul n hfn hgn]; ext x
    have hsum : deriv (∑ r ∈ range (n + 1), fun y => (n.choose r : ℝ) * (deriv^[n - r] f y *
      deriv^[r] g y)) x = ∑ r ∈ range (n + 1), (n.choose r : ℝ) * (deriv^[n + 1 - r] f x * deriv^[r]
      g x + deriv^[n - r] f x * deriv^[r + 1] g x) := by
      have hd : ∀ r ∈ range (n + 1), HasDerivAt (fun y => (n.choose r : ℝ) * (deriv^[n - r] f y *
        deriv^[r] g y)) ((n.choose r : ℝ) * (deriv^[n + 1 - r] f x * deriv^[r] g x +
              deriv^[n - r] f x * deriv^[r + 1] g x)) x := by
        intro r hr; have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : HasDerivAt (deriv^[n - r] f) (deriv^[n + 1 - r] f x) x := by
          have heq : n + 1 - r = (n - r) + 1 := by omega
          rw [heq, iterate_succ_apply']; exact (hcd (n - r) (by omega) hf x).hasDerivAt
        have h2 : HasDerivAt (deriv^[r] g) (deriv^[r + 1] g x) x := by
          rw [iterate_succ_apply']; exact (hcd r hrn hg x).hasDerivAt
        exact (h1.mul h2).const_mul (n.choose r : ℝ)
      exact (HasDerivAt.sum hd).deriv
    change deriv (∑ r ∈ range (n + 1), fun y => (n.choose r : ℝ) * (deriv^[n - r] f y * deriv^[r] g
      y)) x = _
    rw [hsum]; simp_rw [mul_add, sum_add_distrib]
    have hA : ∑ r ∈ range (n + 1), (n.choose r : ℝ) * (deriv^[n + 1 - r] f x * deriv^[r] g x) = ∑ r
      ∈ range (n + 2), (n.choose r : ℝ) * (deriv^[n + 1 - r] f x * deriv^[r] g x) := by
      symm; rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    have hB : ∑ r ∈ range (n + 1), (n.choose r : ℝ) * (deriv^[n - r] f x * deriv^[r + 1] g x) = ∑ r
      ∈ range (n + 2), ((if r = 0 then 0 else n.choose (r - 1)) : ℝ) *
            (deriv^[n + 1 - r] f x * deriv^[r] g x) := by
      symm; rw [sum_range_succ']; simp only [ite_true, zero_mul, add_zero]
      refine sum_congr rfl fun r _ => ?_; simp [Nat.succ_sub_succ]
    rw [hA, hB, ← sum_add_distrib]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    refine sum_congr rfl fun r _ => ?_; rcases r with _ | r
    · simp
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.choose_succ_succ,
        Nat.cast_add, add_mul]
      ring
private lemma inSmoothSobolevCore_zero (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) : InSmoothSobolevCore ω k
    p 0 :=
  ⟨contDiff_const, fun α => by rw [mixedPartial_zero_fun]; exact MemLp.zero⟩
private lemma inSmoothSobolevCore_add {ω : ℝ × ℝ → ℝ} {k : ℕ} {p : ℝ≥0∞} {u v : ℝ × ℝ → ℝ} (hu :
    InSmoothSobolevCore ω k p u) (hv : InSmoothSobolevCore ω k p v) : InSmoothSobolevCore ω k p (u +
    v) :=
  ⟨hu.1.add hv.1, fun α => by
    rw [mixedPartial_add hu.1 hv.1 α.2]; exact (hu.2 α).add (hv.2 α)⟩
private lemma inSmoothSobolevCore_smul {ω : ℝ × ℝ → ℝ} {k : ℕ} {p : ℝ≥0∞} (c : ℝ) {v : ℝ × ℝ → ℝ}
    (hv : InSmoothSobolevCore ω k p v) : InSmoothSobolevCore ω k p (c • v) :=
  ⟨contDiff_const.smul hv.1, fun α => by
    rw [mixedPartial_const_smul]; exact (hv.2 α).const_smul c⟩
private lemma jetOfSmooth_zero (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) :
    jetOfSmooth 0 (inSmoothSobolevCore_zero ω k p) = 0 := by
  refine PiLp.ext fun α => ?_
  change ((inSmoothSobolevCore_zero ω k p).2 α).toLp _ = (0 : Lp ℝ p (weightMeasure ω))
  rw [Lp.ext_iff]
  exact (MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq (mixedPartial_zero_fun _ _)).trans
    (Lp.coeFn_zero ℝ p (weightMeasure ω)).symm)
private lemma jetOfSmooth_add {ω : ℝ × ℝ → ℝ} {k : ℕ} {p : ℝ≥0∞} {u v : ℝ × ℝ → ℝ} (hu :
    InSmoothSobolevCore ω k p u) (hv : InSmoothSobolevCore ω k p v) : jetOfSmooth (u + v)
    (inSmoothSobolevCore_add hu hv) = jetOfSmooth u hu + jetOfSmooth v hv := by
  apply PiLp.ext; intro α
  change ((inSmoothSobolevCore_add hu hv).2 α).toLp _ = (hu.2 α).toLp _ + (hv.2 α).toLp _
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (mixedPartial_add hu.1 hv.1 α.2))
private lemma jetOfSmooth_smul {ω : ℝ × ℝ → ℝ} {k : ℕ} {p : ℝ≥0∞} (c : ℝ) {v : ℝ × ℝ → ℝ} (hv :
    InSmoothSobolevCore ω k p v) :
    jetOfSmooth (c • v) (inSmoothSobolevCore_smul c hv) = c • jetOfSmooth v hv := by
  apply PiLp.ext; intro α; change ((inSmoothSobolevCore_smul c hv).2 α).toLp _ = c • (hv.2 α).toLp _
  rw [← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (mixedPartial_const_smul _ _ c v))
private lemma span_smoothJetRange_eq (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) : (Submodule.span ℝ
    (smoothJetRange ω k p) : Set (SobolevJet ω k p)) = smoothJetRange ω k p := by
  let S : Submodule ℝ (SobolevJet ω k p) :=
    { carrier := smoothJetRange ω k p
      zero_mem' := by
        refine ⟨0, inSmoothSobolevCore_zero ω k p, ?_⟩; exact (jetOfSmooth_zero ω k p).symm
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨u + v, inSmoothSobolevCore_add hu hv, (jetOfSmooth_add hu hv).symm⟩
      smul_mem' := by
        rintro c _ ⟨v, hv, rfl⟩
        exact ⟨c • v, inSmoothSobolevCore_smul c hv, (jetOfSmooth_smul c hv).symm⟩ }
  exact Set.Subset.antisymm (Submodule.span_le (p := S).mpr fun _ h => h) Submodule.subset_span
lemma mem_weightedSobolevSpace_iff {ω : ℝ × ℝ → ℝ} {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevJet
    ω k p) :
    u ∈ weightedSobolevSpace ω k p ↔ u ∈ closure (smoothJetRange ω k p) := by
  change u ∈ closure (Submodule.span ℝ (smoothJetRange ω k p) : Set _) ↔ _
  rw [span_smoothJetRange_eq]
private lemma jetOfSmooth_mem {ω : ℝ × ℝ → ℝ} {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : ℝ × ℝ → ℝ) (hv
    : InSmoothSobolevCore ω k p v) : jetOfSmooth v hv ∈ weightedSobolevSpace ω k p :=
  (mem_weightedSobolevSpace_iff _).mpr (subset_closure ⟨v, hv, rfl⟩)
/-- Exact textbook weighted Sobolev `p`-norm identity on the smooth core `C^{k,p}(ℝ², ω)`. -/
theorem norm_jetOfSmooth_rpow {ω : ℝ × ℝ → ℝ} (hωm : Measurable ω) (hω0 : ∀ z, 0 ≤ ω z) (k : ℕ) {p :
    ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] {v : ℝ × ℝ → ℝ} (hv : InSmoothSobolevCore ω k (ofReal p)
    v) : ‖jetOfSmooth v hv‖ ^ p = ∑ α : MultiIndex k,
        ∫ z : ℝ × ℝ, |mixedPartial (α.1.1, α.1.2) v z| ^ p * ω z := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htr : (ofReal p).toReal = p := toReal_ofReal hp0.le
  rw [PiLp.norm_eq_sum (by rw [htr]; exact hp0), htr, one_div,
    rpow_inv_rpow (sum_nonneg fun _ _ => rpow_nonneg (norm_nonneg _) _) hp0.ne']
  refine sum_congr rfl fun α _ => ?_
  have hlp : ‖(hv.2 α).toLp (mixedPartial (α.1.1, α.1.2) v)‖ = (eLpNorm (mixedPartial (α.1.1, α.1.2)
    v) (ofReal p) (weightMeasure ω)).toReal := by rw [Lp.norm_toLp]
  change ‖(hv.2 α).toLp (mixedPartial (α.1.1, α.1.2) v)‖ ^ p = _
  rw [hlp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ofReal_ne_top
    (hv.2 α).aestronglyMeasurable, htr,
    one_div, toReal_rpow, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  have hfnt : Integrable (fun z => |mixedPartial (α.1.1, α.1.2) v z| ^ p) (weightMeasure ω) := by
    simpa only [htr, norm_eq_abs] using (hv.2 α).integrable_norm_rpow (by positivity) ofReal_ne_top
  have hwd : ∫ z, |mixedPartial (α.1.1, α.1.2) v z| ^ p ∂(weightMeasure ω) =
      ∫ z, |mixedPartial (α.1.1, α.1.2) v z| ^ p * ω z := by
    rw [weightMeasure, integral_withDensity_eq_integral_toReal_smul hωm.ennreal_ofReal (ae_of_all _
      fun _ => ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only; rw [toReal_ofReal (hω0 z), smul_eq_mul, mul_comm]
  rw [← hwd, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _)
    _) hfnt.aestronglyMeasurable]
  congr 2; ext z; rw [← ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, enorm_eq_ofReal_abs]
/-- Injectivity of the jet embedding on `C^{k,p}(ℝ², ω)` for any a.e. -/
lemma jetOfSmooth_injective {ω : ℝ × ℝ → ℝ} (hωm : Measurable ω) (hωp : ∀ᵐ z : ℝ × ℝ, 0 < ω z) {k :
    ℕ} {p : ℝ≥0∞} {u v : ℝ × ℝ → ℝ} (hu : InSmoothSobolevCore ω k p u) (hv : InSmoothSobolevCore ω k
    p v)
    (heq : jetOfSmooth u hu = jetOfSmooth v hv) : u = v := by
  let α₀ : MultiIndex k := ⟨(0, 0), Nat.zero_le k⟩
  have h0 : (hu.2 α₀).toLp (mixedPartial (0, 0) u) = (hv.2 α₀).toLp (mixedPartial (0, 0) v) :=
    congr_fun (congrArg WithLp.ofLp heq) α₀
  have hae_w : u =ᵐ[weightMeasure ω] v := (MemLp.coeFn_toLp (hu.2 α₀)).symm.trans (h0 ▸
    MemLp.coeFn_toLp (hv.2 α₀))
  have hae : u =ᵐ[volume] v := by
    rw [EventuallyEq, weightMeasure, ae_withDensity_iff hωm.ennreal_ofReal] at hae_w
    filter_upwards [hae_w, hωp] with z hz hp; exact hz (ofReal_pos.mpr hp).ne'
  funext z; by_contra hzv
  have hps : 0 < volume {w : ℝ × ℝ | u w ≠ v w} := (isOpen_ne_fun hu.1.continuous
    hv.1.continuous).measure_pos volume ⟨z, hzv⟩
  exact hps.ne' hae
/-- Uniqueness of the continuous linear extension `T : W^{k,p}(ℝ², ω) →L[ℝ] W^{k-1,q}(ℝ², ω)`. -/
theorem extendsPartialX_unique {ω : ℝ × ℝ → ℝ} {k : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {T₁ T₂ : weightedSobolevSpace ω k p →L[ℝ] weightedSobolevSpace ω (k - 1) q} (h₁ :
    ExtendsPartialX ω k p q T₁) (h₂ : ExtendsPartialX ω k p q T₂) :
    T₁ = T₂ := by
  apply ContinuousLinearMap.ext; intro u
  have hcl : IsClosed {w : weightedSobolevSpace ω k p | T₁ w = T₂ w} := isClosed_eq T₁.continuous
    T₂.continuous
  have hmem : ∀ w : weightedSobolevSpace ω k p,
      (w : SobolevJet ω k p) ∈ smoothJetRange ω k p → T₁ w = T₂ w := by
    rintro w ⟨v, hv, hw⟩; obtain ⟨ht₁, he₁⟩ := h₁ v hv w hw; obtain ⟨ht₂, he₂⟩ := h₂ v hv w hw
    apply Subtype.ext; rw [he₁, he₂]
  have hu : (u : SobolevJet ω k p) ∈ closure (smoothJetRange ω k p) := (mem_weightedSobolevSpace_iff
    _).mp u.2
  rw [Metric.mem_closure_iff] at hu
  have hseq : u ∈ closure {w : weightedSobolevSpace ω k p | T₁ w = T₂ w} := by
    rw [Metric.mem_closure_iff]; intro ε hε; obtain ⟨y, hy, hdst⟩ := hu ε hε
    exact ⟨⟨y, (mem_weightedSobolevSpace_iff _).mpr (subset_closure hy)⟩, hmem _ hy, hdst⟩
  change u ∈ {w : weightedSobolevSpace ω k p | T₁ w = T₂ w}; rwa [← hcl.closure_eq]
/-- The canonical index shift `(a, b) ↦ (a + 1, b)` from `MultiIndex (k - 1)`. -/
def shiftXIndex {k : ℕ} (hk : 1 ≤ k) (α : MultiIndex (k - 1)) : MultiIndex k := ⟨(⟨(α.1.1 : ℕ) + 1,
    Nat.succ_lt_succ (Nat.lt_of_lt_of_le α.1.1.2 (Nat.sub_add_cancel hk).le)⟩, ⟨(α.1.2 : ℕ),
    Nat.lt_of_lt_of_le α.1.2.2 (Nat.succ_le_succ (Nat.sub_le k 1))⟩), Nat.le_trans
    (Nat.add_right_comm (α.1.1 : ℕ) 1 (α.1.2 : ℕ) ▸ Nat.succ_le_succ α.2) (Nat.sub_add_cancel
    hk).le⟩
private lemma shiftXIndex_injective {k : ℕ} (hk : 1 ≤ k) : Injective (shiftXIndex hk) := by
  intro α β h
  have h1 : (α.1.1 : ℕ) + 1 = (β.1.1 : ℕ) + 1 := congrArg (fun γ : MultiIndex k => (γ.1.1 : ℕ)) h
  have h2 : (α.1.2 : ℕ) = (β.1.2 : ℕ) := congrArg (fun γ : MultiIndex k => (γ.1.2 : ℕ)) h
  apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> omega
lemma ambientPartialX_bound (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u :
    SobolevJet ω k p) :
    ‖(WithLp.toLp p fun α => u.ofLp (shiftXIndex hk α) : SobolevJet ω (k - 1) p)‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]; rcases eq_or_ne p ⊤ with rfl | hp_top
  · have hne : Nonempty (MultiIndex (k - 1)) := ⟨⟨(0, 0), Nat.zero_le _⟩⟩
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact ciSup_le fun α => le_ciSup (f := fun i => ‖u.ofLp i‖) (Finite.bddAbove_range _)
      (shiftXIndex hk α)
  · have hp1 : (1 : ℝ) ≤ p.toReal := ENNReal.toReal_one ▸ (toReal_le_toReal ENNReal.one_ne_top
      hp_top).mpr Fact.out
    have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    refine rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (norm_nonneg _) _) ?_ (one_div_nonneg.mpr
      hp0.le)
    have hle := Finset.sum_le_univ_sum_of_nonneg (f := fun β : MultiIndex k => ‖u.ofLp β‖ ^
      p.toReal) (s := Finset.univ.map ⟨shiftXIndex hk, shiftXIndex_injective hk⟩) (fun _ =>
      rpow_nonneg (norm_nonneg _) _)
    rwa [Finset.sum_map] at hle
/-- Ambient bounded linear differentiation operator `J ↦ (J_{(a+1, b)})_{a+b ≤ k-1}` of norm. -/
noncomputable def ambientPartialX (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevJet ω k p →L[ℝ] SobolevJet ω (k - 1) p :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp p fun α => u.ofLp (shiftXIndex hk α)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (ambientPartialX_bound ω hk p)
private lemma inSmoothSobolevCore_partialX {ω : ℝ × ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞} {v : ℝ ×
    ℝ → ℝ} (hv : InSmoothSobolevCore ω k p v) :
    InSmoothSobolevCore ω (k - 1) p (partialX v) := by
  refine ⟨?_, fun α => ?_⟩
  · have hv' : ContDiff ℝ ((k - 1) + 1 : ℕ) v := by convert hv.1 using 2; omega
    exact contDiff_partialX hv'
  · rw [mixedPartial_partialX]; exact hv.2 (shiftXIndex hk α)
private lemma ambientPartialX_jetOfSmooth {ω : ℝ × ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞} [Fact (1 ≤
    p)] {v : ℝ × ℝ → ℝ} (hv : InSmoothSobolevCore ω k p v) : ambientPartialX ω hk p (jetOfSmooth v
    hv) = jetOfSmooth (partialX v) (inSmoothSobolevCore_partialX hk hv) := by
  apply PiLp.ext; intro α
  change (hv.2 (shiftXIndex hk α)).toLp _ = ((inSmoothSobolevCore_partialX hk hv).2 α).toLp _
  exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (mixedPartial_partialX _ _ v).symm)
lemma ambientPartialX_maps_sobolev (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] {u
    : SobolevJet ω k p} (hu : u ∈ weightedSobolevSpace ω k p) :
    ambientPartialX ω hk p u ∈ weightedSobolevSpace ω (k - 1) p := by
  rw [mem_weightedSobolevSpace_iff] at hu ⊢
  have hsub : ambientPartialX ω hk p '' smoothJetRange ω k p ⊆ smoothJetRange ω (k - 1) p := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨partialX v, inSmoothSobolevCore_partialX hk hv, ambientPartialX_jetOfSmooth hk hv⟩
  exact closure_mono hsub (image_closure_subset_closure_image (ambientPartialX ω hk p).continuous
    (mem_image_of_mem _ hu))
/-- Canonical bounded linear operator `T = ∂_x : W^{k,p}(ℝ², ω) →L[ℝ] W^{k-1,p}(ℝ², ω)`. -/
noncomputable def partialXOperator (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    weightedSobolevSpace ω k p →L[ℝ] weightedSobolevSpace ω (k - 1) p :=
  ((ambientPartialX ω hk p).comp (weightedSobolevSpace ω k p).subtypeL).codRestrict
    (weightedSobolevSpace ω (k - 1) p) (fun u => ambientPartialX_maps_sobolev ω hk p u.2)
lemma partialXOperator_extends (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ExtendsPartialX ω k p p (partialXOperator ω hk p) := by
  intro v hv u hu; refine ⟨inSmoothSobolevCore_partialX hk hv, ?_⟩
  change ambientPartialX ω hk p (u : SobolevJet ω k p) = _
  rw [hu, ambientPartialX_jetOfSmooth hk hv]
lemma norm_partialXOperator_le_one (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖partialXOperator ω hk p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    have h := (ambientPartialX ω hk p).le_opNorm (u : SobolevJet ω k p)
    have hop : ‖ambientPartialX ω hk p‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact h.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
/-- Exact identification of the order-`0` completion. -/
theorem weightedSobolevSpace_zero_eq_top {ω : ℝ × ℝ → ℝ} (hωi : Integrable ω) {q : ℝ≥0∞} [Fact (1 ≤
    q)] (hqt : q ≠ ⊤) :
    weightedSobolevSpace ω 0 q = ⊤ := by
  have hfn' : IsFiniteMeasure (weightMeasure ω) := ⟨by
      rw [weightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lt_of_le_of_lt (lintegral_mono fun z => by
        rw [enorm_eq_ofReal_abs]; exact ofReal_le_ofReal (le_abs_self _)) hωi.2⟩
  rw [eq_top_iff]; intro u _; rw [mem_weightedSobolevSpace_iff, Metric.mem_closure_iff]; intro ε hε
  let α₀ : MultiIndex 0 := ⟨(0, 0), le_rfl⟩; have hαu : ∀ α : MultiIndex 0, α = α₀ := fun α => by
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;>
      [exact Fin.val_eq_zero α.1.1; exact Fin.val_eq_zero α.1.2]
  have hex : ∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (g : Lp ℝ q μ),
      ∃ (f : ℝ × ℝ → ℝ) (_ : Continuous f) (hm : MemLp f q μ), ‖g - hm.toLp f‖ < ε := by
    intro μ _ g
    obtain ⟨f, _, hd, hfc, hfm⟩ := (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le hqt
      (ofReal_pos.mpr (half_pos hε)).ne'
    refine ⟨f, hfc, hfm, ?_⟩; rw [Lp.norm_def]
    have hcgr : eLpNorm (g - hfm.toLp f) q μ = eLpNorm ((g : ℝ × ℝ → ℝ) - f) q μ := eLpNorm_congr_ae
      ((Lp.coeFn_sub g (hfm.toLp f)).trans ((MemLp.coeFn_toLp hfm).mono fun _ h => by simp [h]))
    rw [hcgr]
    have hle := (toReal_le_toReal (lt_of_le_of_lt hd ofReal_lt_top).ne ofReal_ne_top).mpr hd
    rw [toReal_ofReal (half_pos hε).le] at hle; linarith
  obtain ⟨f, hfc, hmem_q, hdst⟩ := @hex (weightMeasure ω) hfn' (u.ofLp α₀)
  have hv : InSmoothSobolevCore ω 0 q f := ⟨contDiff_zero.mpr hfc, fun α =>
    by rw [hαu α]; exact hmem_q⟩
  refine ⟨jetOfSmooth f hv, ⟨f, hv, rfl⟩, ?_⟩
  have hq0 : 0 < q.toReal := lt_of_lt_of_le zero_lt_one (ENNReal.toReal_one ▸ (toReal_le_toReal
    ENNReal.one_ne_top hqt).mpr Fact.out)
  have hnrm : ∀ w : SobolevJet ω 0 q, ‖w‖ = ‖w.ofLp α₀‖ := fun w => by
    have huniv : (Finset.univ : Finset (MultiIndex 0)) = {α₀} := by ext α; simp [hαu α]
    rw [PiLp.norm_eq_sum hq0, huniv, sum_singleton, one_div, rpow_rpow_inv (norm_nonneg _) hq0.ne']
  rw [dist_eq_norm, hnrm]; exact hdst
/-- Super-exponential 1D weight `ρ_α(x) = exp(-|x|^α)` on `ℝ`. -/
noncomputable def expPowerWeight (α x : ℝ) : ℝ := rexp (-|x| ^ α)
/-- Two-sided Hardy integration operator `(S f)(x) = ∫ t in 0..x, f t` anchored at `0`. -/
noncomputable def hardyOp (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in 0..x, f t
/-- Valid constants `C ≥ 0` in the two-sided weighted `L^p(exp(-|x|^α))` Hardy inequality. -/
def hardyAdmissibleConstants (α p : ℝ) : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∀ f : ℝ → ℝ, AEStronglyMeasurable
    f → Integrable (fun x => |f x| ^ p * expPowerWeight α x) → Integrable (fun x => |hardyOp f x| ^
    p * expPowerWeight α x) ∧ (∫ x, |hardyOp f x| ^ p * expPowerWeight α x) ^ (1 / p) ≤ C * (∫ x, |f
    x| ^ p * expPowerWeight α x) ^ (1 / p)}
private lemma expPowerWeight_pos (α x : ℝ) : 0 < expPowerWeight α x := exp_pos _
private lemma expPowerWeight_even (α x : ℝ) : expPowerWeight α (-x) = expPowerWeight α x := by
  simp [expPowerWeight]
private lemma measurable_expPowerWeight (α : ℝ) : Measurable (expPowerWeight α) :=
    continuous_exp.measurable.comp ((measurable_id.norm.pow_const α).neg)
private lemma rpow_add_ge {α s t : ℝ} (hα : 1 ≤ α) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ^ α + t ^ α ≤ (s + t) ^ α := by
  rcases eq_or_lt_of_le (add_nonneg hs ht) with h0 | hps
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    have hα0 : α ≠ 0 := by linarith
    simp [hs0, ht0, zero_rpow hα0]
  · have h1 : (s / (s + t)) ^ α ≤ s / (s + t) := rpow_le_self_of_le_one (div_nonneg hs hps.le)
      ((div_le_one hps).mpr (by linarith)) hα
    have h2 : (t / (s + t)) ^ α ≤ t / (s + t) := rpow_le_self_of_le_one (div_nonneg ht hps.le)
      ((div_le_one hps).mpr (by linarith)) hα
    rw [div_rpow hs hps.le] at h1; rw [div_rpow ht hps.le] at h2
    have hsum : (s ^ α + t ^ α) / (s + t) ^ α ≤ 1 := by
      rw [add_div]; linarith [add_div s t (s + t), div_self hps.ne']
    exact (div_le_one (rpow_pos_of_pos hps α)).mp hsum
private lemma integrableOn_exp_neg_const_mul_rpow {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => rexp (-c * x ^ α)) (Ioi 0) := by
  have h1' : IntegrableOn (fun x : ℝ => rexp (-c * x ^ α)) (Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
      ((continuous_exp.measurable.comp ((measurable_id.pow_const α).const_mul
        (-c))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
    rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    have : 0 ≤ x ^ α := rpow_nonneg hx.1.le α; nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / α)
  have hnα : 2 < (n : ℝ) * α := by have := (div_lt_iff₀ hα).mp hn; linarith
  have hpow_le : ∀ u : ℝ, 0 ≤ u → u ^ n / (n.factorial : ℝ) ≤ rexp u := fun u hu =>
    Real.pow_div_factorial_le_exp u hu n
  have h2 : IntegrableOn (fun x : ℝ => rexp (-c * x ^ α)) (Ioi 1) := by
    have href : IntegrableOn (fun x : ℝ => ((n.factorial : ℝ) / c ^ n) * x ^ (-(2 : ℝ))) (Ioi 1)
      volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) zero_lt_one).const_mul _
    refine href.mono' ((continuous_exp.measurable.comp ((measurable_id.pow_const α).const_mul
      (-c))).aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
    have hx0 : 0 < x := lt_trans zero_lt_one hx; have hxa : 0 < x ^ α := rpow_pos_of_pos hx0 α
    have hu : 0 < c * x ^ α := mul_pos hc hxa
    rw [norm_eq_abs, abs_of_pos (exp_pos _), show -c * x ^ α = -(c * x ^ α) by ring,
      exp_neg]
    have hstep := hpow_le (c * x ^ α) hu.le
    have hpo : 0 < (c * x ^ α) ^ n / (n.factorial : ℝ) := div_pos (pow_pos hu n) (Nat.cast_pos.mpr
      (Nat.factorial_pos n))
    have hinv : (rexp (c * x ^ α))⁻¹ ≤ (n.factorial : ℝ) / (c * x ^ α) ^ n := by
      have h := (one_div_le_one_div (exp_pos _) hpo).mpr hstep; rwa [one_div, one_div_div] at h
    refine hinv.trans ?_
    rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv ((n.factorial : ℝ) / c ^ n), ← rpow_natCast (x ^
      α) n, ← rpow_mul hx0.le, ← rpow_neg hx0.le]
    refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx.le (by linarith))
      (by positivity)
  have huni : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h => if h1 : x ≤ 1 then Or.inl ⟨h, h1⟩ else Or.inr (lt_of_not_ge h1), fun h => h.elim
      (fun h => h.1) (lt_trans zero_lt_one)⟩
  rw [huni]; exact h1'.union h2
lemma integrable_expPowerWeight {α : ℝ} (hα : 0 < α) : Integrable (expPowerWeight α) := by
  have hps : IntegrableOn (expPowerWeight α) (Ioi 0) := by
    refine (integrableOn_exp_neg_const_mul_rpow hα zero_lt_one).congr_fun (fun x hx => ?_)
      measurableSet_Ioi
    simp [expPowerWeight, abs_of_pos hx.out]
  have hneg : IntegrableOn (expPowerWeight α) (Iio 0) := by
    have hcmp : IntegrableOn (fun x => expPowerWeight α (-x)) (Iio 0) := by
      have : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
      rw [← this]
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage (Homeomorph.neg
        ℝ).measurableEmbedding).mpr hps
    exact hcmp.congr_fun (fun x _ => expPowerWeight_even α x) measurableSet_Iio
  have hae : (Ioi (0 : ℝ) ∪ Iio 0 : Set ℝ) =ᵐ[volume] univ := by
    have hsub : {x : ℝ | ¬(x ∈ Ioi (0 : ℝ) ∪ Iio 0 ↔ x ∈ univ)} = {(0 : ℝ)} := by
      ext x; simp only [mem_union, mem_Ioi, mem_Iio, mem_univ, iff_true, not_or, not_lt,
        mem_singleton_iff]
      exact ⟨fun ⟨a, b⟩ => le_antisymm a b, fun h => ⟨h.le, h.ge⟩⟩
    rw [Filter.eventuallyEq_set, ae_iff, hsub]; exact measure_singleton (0 : ℝ)
  rw [← integrableOn_univ]; exact (hps.union hneg).congr_set_ae hae.symm
private lemma integral_Ioi_add_Iio {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ x, f x = (∫ x in Ioi (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f (-x) := by
  have hdsj : Disjoint (Ioi (0 : ℝ)) (Iic 0) := disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.out
    h1.out
  have huni : Ioi (0 : ℝ) ∪ Iic 0 = univ := by
    ext x; simp only [mem_union, mem_Ioi, mem_Iic, mem_univ, iff_true]; exact lt_or_ge 0 x
  rw [← setIntegral_univ, ← huni,
    setIntegral_union hdsj measurableSet_Iic hf.integrableOn hf.integrableOn]
  congr 1; have hio : ∫ x in Iic (0 : ℝ), f x = ∫ x in Iio (0 : ℝ), f x := setIntegral_congr_set
    (Iio_ae_eq_Iic.symm)
  rw [hio]; have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding f (Iio 0)
  have hpre : (fun x : ℝ => -x) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
  rw [hpre] at h1; exact h1.symm
private lemma integrable_of_Ioi_and_neg {f : ℝ → ℝ} (h1 : IntegrableOn f (Ioi 0)) (h2 : IntegrableOn
    (fun x => f (-x)) (Ioi 0)) :
    Integrable f := by
  have hneg : IntegrableOn f (Iio 0) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
    rw [← hpre] at h2
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp h2
  have hae : (Ioi (0 : ℝ) ∪ Iio 0 : Set ℝ) =ᵐ[volume] univ := by
    have hsub : {x : ℝ | ¬(x ∈ Ioi (0 : ℝ) ∪ Iio 0 ↔ x ∈ univ)} = {(0 : ℝ)} := by
      ext x; simp only [mem_union, mem_Ioi, mem_Iio, mem_univ, iff_true, not_or, not_lt,
        mem_singleton_iff]
      exact ⟨fun ⟨a, b⟩ => le_antisymm a b, fun h => ⟨h.le, h.ge⟩⟩
    rw [Filter.eventuallyEq_set, ae_iff, hsub]; exact measure_singleton (0 : ℝ)
  rw [← integrableOn_univ]; exact (h1.union hneg).congr_set_ae hae.symm
private lemma integrable_rpow_mul_expPowerWeight {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m * expPowerWeight α x) := by
  suffices hps : IntegrableOn (fun x : ℝ => x ^ m * rexp (-x ^ α)) (Ioi 0) volume by
    refine integrable_of_Ioi_and_neg (hps.congr_fun (fun x hx =>
      by simp [expPowerWeight, abs_of_pos hx.out]) measurableSet_Ioi)
      (hps.congr_fun (fun x hx => by simp [expPowerWeight, abs_of_pos hx.out]) measurableSet_Ioi)
  obtain ⟨n, hn⟩ := exists_nat_gt (((m : ℝ) + 2) / α)
  have hnα : (m : ℝ) + 2 < (n : ℝ) * α := by have := (div_lt_iff₀ hα).mp hn; linarith
  have hme : Measurable (fun x : ℝ => x ^ m * rexp (-x ^ α)) := (measurable_id.pow_const m).mul
    (continuous_exp.measurable.comp (measurable_id.pow_const α).neg)
  have h1 : IntegrableOn (fun x : ℝ => x ^ m * rexp (-x ^ α)) (Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono' hme.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
    rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le m) (exp_pos _).le)]
    exact mul_le_one₀ (pow_le_one₀ hx.1.le hx.2) (exp_pos _).le (exp_le_one_iff.mpr
      (by linarith [rpow_nonneg hx.1.le α]))
  have h2 : IntegrableOn (fun x : ℝ => x ^ m * rexp (-x ^ α)) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) zero_lt_one).const_mul
      (n.factorial : ℝ)).mono' hme.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
    have hx0 : 0 < x := lt_trans zero_lt_one hx; have hxa : 0 < x ^ α := rpow_pos_of_pos hx0 α
    rw [norm_eq_abs, abs_of_pos (mul_pos (pow_pos hx0 m) (exp_pos _)), exp_neg]
    have hstep := Real.pow_div_factorial_le_exp (x ^ α) hxa.le n
    have hinv : (rexp (x ^ α))⁻¹ ≤ (n.factorial : ℝ) * x ^ (-((n : ℝ) * α)) := by
      have h := (one_div_le_one_div (exp_pos _) (div_pos (pow_pos hxa n) (Nat.cast_pos.mpr
        (Nat.factorial_pos n)))).mpr hstep
      rw [one_div, one_div_div, div_eq_mul_inv, ← rpow_natCast (x ^ α) n, ← rpow_mul hx0.le,
        mul_comm α (n : ℝ), ← rpow_neg hx0.le] at h
      exact h
    calc x ^ m * (rexp (x ^ α))⁻¹ ≤ x ^ (m : ℝ) * ((n.factorial : ℝ) * x ^ (-((n : ℝ) * α))) := by
          rw [rpow_natCast]; exact mul_le_mul_of_nonneg_left hinv (pow_nonneg hx0.le m)
      _ = (n.factorial : ℝ) * x ^ ((m : ℝ) - (n : ℝ) * α) := by
          rw [← mul_assoc, mul_comm (x ^ (m : ℝ)), mul_assoc, ← rpow_add hx0, ← sub_eq_add_neg]
      _ ≤ (n.factorial : ℝ) * x ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx.le (by linarith))
            (Nat.cast_nonneg _)
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h => if hle : x ≤ 1 then Or.inl ⟨h, hle⟩ else Or.inr (lt_of_not_ge hle), fun h =>
      h.elim (fun h => h.1) (lt_trans zero_lt_one)⟩
  rw [hu]; exact h1.union h2
private lemma integrable_exp_linear_mul_expPowerWeight {α : ℝ} (hα : 1 < α) (c : ℝ) :
    Integrable (fun x : ℝ => rexp (c * x) * expPowerWeight α x) := by
  have hhlf : ∀ b : ℝ, IntegrableOn (fun x : ℝ => rexp (b * x - x ^ α)) (Ioi 0) := by
    intro b; let R : ℝ := max 1 ((max (|b| + 1) 1) ^ (1 / (α - 1)))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hme : Continuous (fun x : ℝ => rexp (b * x - x ^ α)) := continuous_exp.comp
      ((continuous_const.mul continuous_id).sub (continuous_id.rpow_const fun _ => Or.inr
      (by linarith)))
    have h1 : IntegrableOn (fun x : ℝ => rexp (b * x - x ^ α)) (Ioc 0 R) :=
      (hme.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun x : ℝ => rexp (b * x - x ^ α)) (Ioi R) := by
      have href : IntegrableOn (fun x : ℝ => rexp (-x)) (Ioi R) :=
        ((integrableOn_exp_neg_const_mul_rpow zero_lt_one zero_lt_one).mono_set (Ioi_subset_Ioi
        (lt_of_lt_of_le zero_lt_one hR1).le)).congr_fun (fun _ _ => by simp [rpow_one])
        measurableSet_Ioi
      refine href.mono' hme.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun x hx
        => ?_)
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (hR1.trans hx.le)
      rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]; have hge : |b| + 1 ≤ x ^ (α - 1) := by
        have hRr : (max (|b| + 1) 1) ^ (1 / (α - 1)) ≤ x := (le_max_right _ _).trans hx.le
        have hpow := rpow_le_rpow (by positivity) hRr (sub_pos.mpr hα).le
        rw [← rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hα).ne',
          rpow_one] at hpow
        exact (le_max_left _ _).trans hpow
      have hxa : x ^ α = x * x ^ (α - 1) := by
        conv_lhs => rw [show α = 1 + (α - 1) by ring, rpow_add hx0, rpow_one]
      have hbx : b * x ≤ |b| * x := mul_le_mul_of_nonneg_right (le_abs_self b) hx0.le
      rw [hxa]; nlinarith [mul_le_mul_of_nonneg_left hge hx0.le]
    have hu : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h => if hle : x ≤ R then Or.inl ⟨h, hle⟩ else Or.inr (lt_of_not_ge hle), fun h =>
        h.elim (fun h => h.1) (lt_trans (lt_of_lt_of_le zero_lt_one hR1))⟩
    rw [hu]; exact h1.union h2
  refine integrable_of_Ioi_and_neg ((hhlf c).congr_fun (fun x hx => by
      simp only [expPowerWeight, abs_of_pos hx.out, ← exp_add, sub_eq_add_neg])
      measurableSet_Ioi)
    ((hhlf (-c)).congr_fun (fun x hx => by
      simp only [expPowerWeight, abs_neg, abs_of_pos hx.out, ← exp_add, sub_eq_add_neg, neg_mul,
        mul_neg])
      measurableSet_Ioi)
/-- Exact super-exponential membership threshold (`α > 1`). -/
theorem integrable_exp_expPowerWeight_iff {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) : (Integrable (fun x :
    ℝ => |x| ^ p * expPowerWeight α x) ∧ Integrable (fun x : ℝ => |rexp x| ^ p * expPowerWeight α
    x)) ↔ 1 < α := by
  constructor
  · rintro ⟨_, hexp⟩; by_contra hle; have hα1 : α ≤ 1 := not_lt.mp hle
    have hge1 : ∀ x ∈ Ioi (1 : ℝ), (1 : ℝ) ≤ |rexp x| ^ p * expPowerWeight α x := by
      intro x hx; have hx0 : 0 < x := lt_trans zero_lt_one hx
      rw [abs_of_pos (exp_pos x), rpow_def_of_pos (exp_pos x), log_exp, expPowerWeight,
        abs_of_pos hx0, ← exp_add, one_le_exp_iff]
      have hxa : x ^ α ≤ x := by simpa [rpow_one] using rpow_le_rpow_of_exponent_le hx.le hα1
      nlinarith
    have hfn' : volume (Ioi (1 : ℝ)) < ⊤ := by
      have hi := hexp.integrableOn (s := Ioi 1)
      have h1 : ∫⁻ _ in Ioi (1 : ℝ), (1 : ℝ≥0∞) ≤ ∫⁻ x in Ioi (1 : ℝ), ‖|rexp x| ^ p *
        expPowerWeight α x‖ₑ :=
        setLIntegral_mono' measurableSet_Ioi fun x hx => by
          have hnn : 0 ≤ |rexp x| ^ p := rpow_nonneg (abs_nonneg _) p
          have hw0 : 0 ≤ expPowerWeight α x := (expPowerWeight_pos α x).le
          rw [enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hnn hw0)]
          simpa using ofReal_le_ofReal (hge1 x hx)
      simp only [lintegral_const, one_mul, Measure.restrict_apply, MeasurableSet.univ, univ_inter]
        at h1
      exact lt_of_le_of_lt h1 hi.2
    simp at hfn'
  · intro h1; refine ⟨?_, ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_gt p
      refine ((integrable_expPowerWeight hα).add (integrable_rpow_mul_expPowerWeight hα m)).mono'
        (((measurable_id.norm.pow_const p).mul (measurable_expPowerWeight α)).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      have hw : 0 < expPowerWeight α x := expPowerWeight_pos α x
      have hnn : 0 ≤ |x| ^ p := rpow_nonneg (abs_nonneg x) p
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hw.le), Pi.add_apply]
      rw [show expPowerWeight α x + |x| ^ m * expPowerWeight α x = (1 + |x| ^
        m) * expPowerWeight α x by ring]
      refine mul_le_mul_of_nonneg_right ?_ hw.le; rcases le_or_gt |x| 1 with hx1 | hx1
      · linarith [rpow_le_one (abs_nonneg x) hx1 (show 0 ≤ p by linarith),
          pow_nonneg (abs_nonneg x) m]
      · have : |x| ^ p ≤ |x| ^ m := by
          rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hx1.le hm.le
        linarith
    · refine (integrable_exp_linear_mul_expPowerWeight h1 p).congr (Eventually.of_forall fun x =>
        ?_)
      dsimp only; rw [abs_of_pos (exp_pos x), rpow_def_of_pos (exp_pos x), log_exp, mul_comm p x]
private lemma locallyIntegrable_of_expPowerWeight {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f) (hf : Integrable (fun x => |f x| ^ p * expPowerWeight α x)) :
    LocallyIntegrable f := by
  refine locallyIntegrable_iff.mpr fun K hKc => ?_
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℝ); let B : ℝ := max R 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hm : ∀ x ∈ K, rexp (-B ^ α) ≤ expPowerWeight α x := fun x hx => by
    have hxB : |x| ≤ B := by
      have := hR hx; rw [mem_closedBall, dist_eq, sub_zero] at this
      exact this.trans (le_max_left R 1)
    rw [expPowerWeight, exp_le_exp, neg_le_neg_iff]; exact rpow_le_rpow (abs_nonneg x) hxB hα.le
  have hfp : IntegrableOn (fun x => |f x| ^ p) K := by
    refine ((hf.integrableOn (s := K)).const_mul (rexp (B ^ α))).mono' ((continuous_rpow_const
      (by linarith : 0 ≤ p)).comp_aestronglyMeasurable
        hfm.restrict.norm)
      ((ae_restrict_mem hKc.measurableSet).mono fun x hx => ?_)
    have hnn : 0 ≤ |f x| ^ p := rpow_nonneg (abs_nonneg _) p
    rw [norm_eq_abs, abs_of_nonneg hnn]
    calc |f x| ^ p = rexp (B ^ α) * (|f x| ^ p * rexp (-B ^ α)) := by
          rw [← mul_assoc, mul_comm (rexp (B ^ α)), mul_assoc, ← exp_add, add_neg_cancel, exp_zero,
            mul_one]
      _ ≤ rexp (B ^ α) * (|f x| ^ p * expPowerWeight α x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm x hx) hnn) (exp_pos _).le
  refine ((integrableOn_const (C := (1 : ℝ)) (hs := hKc.measure_lt_top.ne)).add hfp).mono'
    hfm.restrict (Eventually.of_forall fun x => ?_)
  rw [norm_eq_abs]; change |f x| ≤ 1 + |f x| ^ p
  rcases le_or_gt |f x| 1 with h1 | h1
  · linarith [rpow_nonneg (abs_nonneg (f x)) p]
  · linarith [show |f x| ≤ |f x| ^ p by
      simpa [rpow_one] using rpow_le_rpow_of_exponent_le h1.le hp]
private lemma continuous_hardyOp {f : ℝ → ℝ} (hf : LocallyIntegrable f) : Continuous (hardyOp f) :=
    intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_iff.mpr
    ((hf.integrableOn_isCompact isCompact_uIcc).mono_set Ioc_subset_Icc_self)) 0
private lemma hardyOp_zero_arg (f : ℝ → ℝ) : hardyOp f 0 = 0 := intervalIntegral.integral_same
lemma hardyOp_neg (f : ℝ → ℝ) (x : ℝ) : hardyOp f (-x) = -hardyOp (fun t => f (-t)) x := by
  unfold hardyOp; have h : ∫ t in 0..x, f (-t) = ∫ t in (-x)..(0 : ℝ), f t := by
    simpa only [neg_zero] using intervalIntegral.integral_comp_neg f (a := 0) (b := x)
  rw [h, integral_symm 0 (-x), neg_neg]
/-- Exact Gamma evaluation of the half-line super-exponential integral. -/
theorem integral_Ioi_exp_neg_rpow_eq_gamma {α : ℝ} (hα : 0 < α) :
    ∫ x in Ioi (0 : ℝ), rexp (-x ^ α) = Gamma (1 + 1 / α) := by
  have h1a : 0 < 1 / α := one_div_pos.mpr hα
  rw [add_comm, Gamma_add_one h1a.ne', Gamma_eq_integral h1a]
  have hsu := integral_comp_rpow_Ioi (fun x : ℝ => rexp (-x ^ α)) h1a.ne'
  simp only [abs_of_pos h1a, smul_eq_mul, mul_assoc, integral_const_mul] at hsu
  have hsu' : (1 / α) * ∫ x in Ioi (0 : ℝ), x ^ (1 / α - 1) * rexp (-((x ^ (1 / α)) ^ α)) = ∫ y in
    Ioi (0 : ℝ), rexp (-y ^ α) := hsu
  rw [← hsu']; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [← rpow_mul hu.out.le, one_div_mul_cancel hα.ne', rpow_one, mul_comm]
/-- Mill's ratio upper bound for `α ≥ 1`. -/
lemma mills_ratio_expPower_le {α t : ℝ} (hα : 1 ≤ α) (ht : 0 ≤ t) : ∫ x in Ioi t, rexp (-x ^ α) ≤
      (∫ s in Ioi (0 : ℝ), rexp (-s ^ α)) * rexp (-t ^ α) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα; have hshift : ∫ x in Ioi t, rexp (-x ^ α) =
      ∫ s in Ioi (0 : ℝ), rexp (-(s + t) ^ α) := by
    have hpre : (fun s : ℝ => s + t) ⁻¹' Ioi t = Ioi (0 : ℝ) := by ext s; simp
    have hmp := (measurePreserving_add_right volume t).setIntegral_preimage_emb (Homeomorph.addRight
      t).measurableEmbedding (fun x : ℝ => rexp (-x ^ α)) (Ioi t)
    rw [hpre] at hmp; exact hmp.symm
  rw [hshift, mul_comm, ← integral_const_mul]
  have hint_rhs : IntegrableOn (fun s : ℝ => rexp (-t ^ α) * rexp (-s ^ α)) (Ioi 0) volume :=
    ((integrableOn_exp_neg_const_mul_rpow hα0 zero_lt_one).congr_fun (fun s _ => by simp)
      measurableSet_Ioi).const_mul _
  have hint_lhs : IntegrableOn (fun s : ℝ => rexp (-(s + t) ^ α)) (Ioi 0) := by
    refine hint_rhs.mono' ((continuous_exp.measurable.comp (((measurable_id.add_const t).pow_const
      α).neg)).aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    rw [norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
    linarith [rpow_add_ge hα hs.out.le ht]
  refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun s hs => ?_
  rw [← exp_add, exp_le_exp]; linarith [rpow_add_ge hα hs.out.le ht]
private lemma hardy_expPower_l1_halfline {α : ℝ} (hα : 1 ≤ α) {f : ℝ → ℝ} (hfm :
    AEStronglyMeasurable f) (hf : IntegrableOn (fun x => |f x| * rexp (-x ^ α)) (Ioi 0)) :
    IntegrableOn (fun x => |hardyOp f x| * rexp (-x ^ α)) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), |hardyOp f
    x| * rexp (-x ^ α) ≤ (∫ s in Ioi (0 : ℝ), rexp (-s ^ α)) *
          ∫ x in Ioi (0 : ℝ), |f x| * rexp (-x ^ α) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα; let C : ℝ := ∫ s in Ioi (0 : ℝ), rexp (-s ^ α)
  have hC0 : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le
  let g : ℝ → ℝ := hfm.mk f; have hgm : StronglyMeasurable g := hfm.stronglyMeasurable_mk
  have hfg : f =ᵐ[volume] g := hfm.ae_eq_mk
  have hg_nn : Measurable (fun t : ℝ => ofReal |g t|) := hgm.measurable.norm.ennreal_ofReal
  have hbound_ae : ∀ x ∈ Ioi (0 : ℝ), ofReal (|hardyOp f x| * rexp (-x ^ α)) ≤
        (∫⁻ t in Ioo 0 x, ofReal |g t|) * ofReal (rexp (-x ^ α)) := by
    intro x hx; rw [ofReal_mul (abs_nonneg _)]; refine mul_le_mul_left ?_ _
    have heq : hardyOp f x = ∫ t in Ioo (0 : ℝ) x, g t := by
      rw [hardyOp, integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo (hfg.mono fun t ht _ => ht)
    rw [heq]
    by_cases hgi : IntegrableOn (fun t => |g t|) (Ioo 0 x)
    · calc ofReal |∫ t in Ioo (0 : ℝ) x, g t| ≤ ofReal (∫ t in Ioo (0 : ℝ) x, |g t|) :=
        ofReal_le_ofReal (norm_integral_le_integral_norm g)
        _ = ∫⁻ t in Ioo (0 : ℝ) x, ofReal |g t| :=
            ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => abs_nonneg _)
    · have hgi' : ¬IntegrableOn g (Ioo 0 x) := fun h => hgi h.norm
      rw [integral_undef hgi', abs_zero, ofReal_zero]; exact bot_le
  have hton : ∫⁻ x in Ioi (0 : ℝ), (∫⁻ t in Ioo 0 x, ofReal |g t|) * ofReal (rexp (-x ^ α)) = ∫⁻ t
    in Ioi (0 : ℝ), ofReal |g t| * ∫⁻ x in Ioi t, ofReal (rexp (-x ^ α)) := by
    have hK : ∀ x : ℝ, (∫⁻ t in Ioo 0 x, ofReal |g t|) * ofReal (rexp (-x ^ α)) = ∫⁻ t in Ioi (0 :
      ℝ), (Ioi t).indicator (fun y => ofReal |g t| * ofReal (rexp (-y ^ α))) x := by
      intro x; rw [← lintegral_mul_const _ hg_nn]
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      congr 1; ext t
      by_cases ht : t ∈ Ioi (0 : ℝ) <;> by_cases htx : x ∈ Ioi t
      · have h1 : t ∈ Ioo 0 x := ⟨ht, htx⟩
        rw [indicator_of_mem h1, indicator_of_mem ht, indicator_of_mem htx]
      · have h1 : t ∉ Ioo 0 x := fun h => htx h.2
        rw [indicator_of_notMem h1, indicator_of_mem ht, indicator_of_notMem htx]
      · have h1 : t ∉ Ioo 0 x := fun h => ht h.1
        rw [indicator_of_notMem h1, indicator_of_notMem ht]
      · have h1 : t ∉ Ioo 0 x := fun h => ht h.1
        rw [indicator_of_notMem h1, indicator_of_notMem ht]
    simp_rw [hK]; rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hsub_t : Ioi t ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ht.out.le
      have hexp_m : Measurable (fun x : ℝ => ofReal (rexp (-x ^ α))) :=
        (continuous_exp.measurable.comp (measurable_id.pow_const α).neg).ennreal_ofReal
      rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_left hsub_t,
        lintegral_const_mul _ hexp_m]
    · have hm_prod : Measurable (fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) (p.1
        - p.2) * (ofReal |g p.2| * ofReal (rexp (-p.1 ^ α)))) := ((measurable_const.indicator
        measurableSet_Ioi).comp (measurable_fst.sub measurable_snd)).mul ((hg_nn.comp
        measurable_snd).mul ((continuous_exp.measurable.comp ((measurable_fst.pow_const
        α).neg)).ennreal_ofReal))
      refine hm_prod.aemeasurable.congr (Eventually.of_forall fun p => ?_)
      change (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) (p.1 - p.2) * (ofReal |g p.2| * ofReal
        (rexp (-p.1 ^ α))) = (Ioi p.2).indicator (fun y => ofReal |g p.2| * ofReal (rexp (-y ^ α)))
        p.1
      by_cases h : p.2 < p.1
      · have hsub : p.1 - p.2 ∈ Ioi (0 : ℝ) := sub_pos.mpr h; have hp1 : p.1 ∈ Ioi p.2 := h
        rw [indicator_of_mem hsub, one_mul, indicator_of_mem hp1]
      · have hsub : p.1 - p.2 ∉ Ioi (0 : ℝ) := fun hs => h (sub_pos.mp hs.out)
        have hp1 : p.1 ∉ Ioi p.2 := h
        rw [indicator_of_notMem hsub, zero_mul, indicator_of_notMem hp1]
  have hl₀ : ∫⁻ x in Ioi (0 : ℝ), ofReal (|hardyOp f x| * rexp (-x ^ α)) ≤ ofReal C *
        ∫⁻ t in Ioi (0 : ℝ), ofReal (|f t| * rexp (-t ^ α)) := by
    refine (setLIntegral_mono' measurableSet_Ioi hbound_ae).trans ?_; rw [hton]
    have hcgr : ∫⁻ t in Ioi (0 : ℝ), ofReal |g t| * (∫⁻ x in Ioi t, ofReal (rexp (-x ^ α))) ≤ ∫⁻ t
      in Ioi (0 : ℝ), ofReal C * ofReal (|g t| * rexp (-t ^ α)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have htail_int : IntegrableOn (fun x : ℝ => rexp (-x ^ α)) (Ioi t) :=
        ((integrableOn_exp_neg_const_mul_rpow hα0 zero_lt_one).congr_fun (fun x _ => by simp)
        measurableSet_Ioi).mono_set (Ioi_subset_Ioi ht.le)
      have htail_eq : ∫⁻ x in Ioi t, ofReal (rexp (-x ^ α)) = ofReal (∫ x in Ioi t, rexp (-x ^ α))
        := (ofReal_integral_eq_lintegral_ofReal htail_int (ae_of_all _ fun _ => (exp_pos
        _).le)).symm
      calc ofReal |g t| * ∫⁻ x in Ioi t, ofReal (rexp (-x ^ α))
          = ofReal (∫ x in Ioi t, rexp (-x ^ α)) * ofReal |g t| := by rw [htail_eq, mul_comm]
        _ ≤ ofReal (C * rexp (-t ^ α)) * ofReal |g t| :=
            mul_le_mul_left (ofReal_le_ofReal (mills_ratio_expPower_le hα ht.out.le)) _
        _ = ofReal C * ofReal (|g t| * rexp (-t ^ α)) := by
            rw [ofReal_mul hC0, ofReal_mul (abs_nonneg _)]; ring
    refine hcgr.trans ?_; have hgm_exp : Measurable (fun t : ℝ => ofReal (|g t| * rexp (-t ^ α))) :=
      (hgm.measurable.norm.mul (continuous_exp.measurable.comp (measurable_id.pow_const
      α).neg)).ennreal_ofReal
    rw [lintegral_const_mul _ hgm_exp]
    exact mul_le_mul_right (le_of_eq (lintegral_congr_ae ((ae_restrict_of_ae hfg).mono fun t ht =>
      by simp only [ht]))) _
  have hf_lint : ∫⁻ t in Ioi (0 : ℝ), ofReal (|f t| * rexp (-t ^ α)) = ofReal (∫ t in Ioi (0 :
    ℝ), |f t| * rexp (-t ^ α)) := (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ =>
    mul_nonneg (abs_nonneg _) (exp_pos _).le)).symm
  rw [hf_lint, ← ofReal_mul hC0] at hl₀
  have hflc : ∀ b : ℝ, 0 < b → IntegrableOn f (Ioc 0 b) := fun b hb => by
    refine ((hf.mono_set Ioc_subset_Ioi_self).const_mul (rexp (b ^ α))).mono' hfm.restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
    rw [norm_eq_abs]; have hxb : x ^ α ≤ b ^ α := rpow_le_rpow hx.1.le hx.2 hα0.le
    have hexp : 1 ≤ rexp (b ^ α) * rexp (-x ^ α) := by rw [← exp_add, one_le_exp_iff]; linarith
    calc |f x| = |f x| * 1 := (mul_one _).symm
      _ ≤ |f x| * (rexp (b ^ α) * rexp (-x ^ α)) := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      _ = rexp (b ^ α) * (|f x| * rexp (-x ^ α)) := by ring
  have hcont_pos : ContinuousOn (hardyOp f) (Ioi 0) := fun x hx => by
    have hx0 : 0 < x := hx; have hhi : IntervalIntegrable f volume 0 (x + 1) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact hflc (x + 1) (by linarith)
    have hc : ContinuousOn (hardyOp f) (Ioo 0 (x + 1)) :=
      (intervalIntegral.continuousOn_primitive_interval' hhi
      (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)).mono
        (by rw [uIcc_of_le (by linarith)]; exact Ioo_subset_Icc_self)
    exact (hc.continuousAt (Ioo_mem_nhds hx0 (by linarith))).continuousWithinAt
  have hu_asm : AEStronglyMeasurable (fun x => |hardyOp f x| * rexp (-x ^ α)) (volume.restrict (Ioi
    0)) := (hcont_pos.norm.mul (continuous_exp.comp_continuousOn ((continuousOn_id.rpow_const fun _
    _ => Or.inr hα0.le).neg))).aestronglyMeasurable measurableSet_Ioi
  have hunt : IntegrableOn (fun x => |hardyOp f x| * rexp (-x ^ α)) (Ioi 0) := by
    refine ⟨hu_asm, ?_⟩; change ∫⁻ x in Ioi (0 : ℝ), ‖|hardyOp f x| * rexp (-x ^ α)‖ₑ < ⊤
    have heq : ∫⁻ x in Ioi (0 : ℝ), ‖|hardyOp f x| * rexp (-x ^ α)‖ₑ = ∫⁻ x in Ioi (0 : ℝ), ofReal
      (|hardyOp f x| * rexp (-x ^ α)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun x _ => by
        rw [enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le)]
    rw [heq]; exact lt_of_le_of_lt hl₀ ofReal_lt_top
  refine ⟨hunt, ?_⟩
  have hu_lint := (ofReal_integral_eq_lintegral_ofReal hunt (ae_of_all _ fun _ => mul_nonneg
    (abs_nonneg _) (exp_pos _).le)).symm
  rw [hu_lint] at hl₀
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (setIntegral_nonneg measurableSet_Ioi fun _ _
    => mul_nonneg (abs_nonneg _) (exp_pos _).le))).mp hl₀
/-- Exact sharp two-sided `L^1(ℝ, exp(-|x|^α))` Hardy inequality (`α ≥ 1`). -/
theorem hardy_expPower_l1_isLeast {α : ℝ} (hα : 1 ≤ α) :
    IsLeast (hardyAdmissibleConstants α 1) (Gamma (1 + 1 / α)) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα; rw [← integral_Ioi_exp_neg_rpow_eq_gamma hα0]
  let C : ℝ := ∫ s in Ioi (0 : ℝ), rexp (-s ^ α)
  have hC0 : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le
  refine ⟨⟨hC0, fun f hfm hf => ?_⟩, fun K ⟨hK0, hK⟩ => ?_⟩
  · simp only [rpow_one, one_div, inv_one] at hf ⊢
    have hfs : IntegrableOn (fun x => |f x| * rexp (-x ^ α)) (Ioi 0) := hf.integrableOn.congr_fun
      (fun x hx => by simp [expPowerWeight, abs_of_pos hx.out])
        measurableSet_Ioi
    have hfn_m : AEStronglyMeasurable (fun x => f (-x)) := hfm.comp_quasiMeasurePreserving
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving
    have hfng : IntegrableOn (fun x => |f (-x)| * rexp (-x ^ α)) (Ioi 0) := by
      have hc : Integrable (fun x => |f (-x)| * expPowerWeight α (-x)) :=
        ((Measure.measurePreserving_neg volume).integrable_comp_emb (Homeomorph.neg
        ℝ).measurableEmbedding).mpr hf
      exact hc.integrableOn.congr_fun (fun x hx => by simp [expPowerWeight, abs_of_pos hx.out])
        measurableSet_Ioi
    obtain ⟨hi1, hb1⟩ := hardy_expPower_l1_halfline hα hfm hfs
    obtain ⟨hi2, hb2⟩ := hardy_expPower_l1_halfline hα hfn_m hfng
    have hint : Integrable (fun x => |hardyOp f x| * expPowerWeight α x) :=
      integrable_of_Ioi_and_neg (hi1.congr_fun (fun x hx =>
      by simp [expPowerWeight, abs_of_pos hx.out]) measurableSet_Ioi)
        (hi2.congr_fun (fun x hx => by
          simp [expPowerWeight, abs_of_pos hx.out, hardyOp_neg]) measurableSet_Ioi)
    refine ⟨hint, ?_⟩; rw [integral_Ioi_add_Iio hint, integral_Ioi_add_Iio hf, mul_add]
    have he1 : ∫ x in Ioi (0 : ℝ), |hardyOp f x| * expPowerWeight α x = ∫ x in Ioi (0 : ℝ), |hardyOp
      f x| * rexp (-x ^ α) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp [expPowerWeight, abs_of_pos hx.out]
    have he2 : ∫ x in Ioi (0 : ℝ), |hardyOp f (-x)| * expPowerWeight α (-x) = ∫ x in Ioi (0 :
      ℝ), |hardyOp (fun t => f (-t)) x| * rexp (-x ^ α) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp [expPowerWeight, abs_of_pos hx.out, hardyOp_neg]
    have hf1 : ∫ x in Ioi (0 : ℝ), |f x| * expPowerWeight α x = ∫ x in Ioi (0 : ℝ), |f x| * rexp (-x
      ^ α) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp [expPowerWeight, abs_of_pos hx.out]
    have hf2 : ∫ x in Ioi (0 : ℝ), |f (-x)| * expPowerWeight α (-x) = ∫ x in Ioi (0 : ℝ), |f (-x)| *
      rexp (-x ^ α) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp [expPowerWeight, abs_of_pos hx.out]
    rw [he1, he2, hf1, hf2]; exact add_le_add hb1 hb2
  · have hstep : ∀ n : ℕ, ∫ x in Ioi (1 / ((n : ℝ) + 1)), rexp (-x ^ α) ≤ K := by
      intro n; let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
      let fn : ℝ → ℝ := (Ioo 0 ε).indicator fun _ => 1 / ε
      have hfn_m : Measurable fn := measurable_const.indicator measurableSet_Ioo
      have hfn_int : Integrable (fun x => |fn x| ^ (1 : ℝ) * expPowerWeight α x) := by
        refine ((integrable_expPowerWeight hα0).const_mul (1 / ε)).mono' ((hfn_m.norm.pow_const
          1).mul (measurable_expPowerWeight α)).aestronglyMeasurable (Eventually.of_forall fun x =>
          ?_)
        rw [rpow_one, norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg (fn x)) (expPowerWeight_pos
          α x).le)]
        by_cases hx : x ∈ Ioo 0 ε
        · simp [fn, hx, abs_of_pos hε, mul_comm]
        · simp only [fn, indicator_of_notMem hx, abs_zero, zero_mul]
          exact mul_nonneg (one_div_nonneg.mpr hε.le) (expPowerWeight_pos α x).le
      obtain ⟨hunt, hbd⟩ := hK fn hfn_m.aestronglyMeasurable hfn_int
      simp only [rpow_one, one_div, inv_one] at hbd hunt
      have hfn_le1 : ∫ x, |fn x| * expPowerWeight α x ≤ 1 := by
        have heq : (fun x => |fn x| * expPowerWeight α x) =
            (Ioo 0 ε).indicator (fun x => ε⁻¹ * expPowerWeight α x) := by
          ext x; by_cases hx : x ∈ Ioo 0 ε <;> simp [fn, hx, abs_of_pos hε]
        rw [heq, integral_indicator measurableSet_Ioo, integral_const_mul]
        have hle : ∫ x in Ioo 0 ε, expPowerWeight α x ≤ ∫ _ in Ioo 0 ε, (1 : ℝ) :=
          setIntegral_mono_on (integrable_expPowerWeight hα0).integrableOn
            (integrableOn_const (hs := by simp)) measurableSet_Ioo fun x _ => by
              rw [expPowerWeight, exp_le_one_iff]; linarith [rpow_nonneg (abs_nonneg x) α]
        have hvol : ∫ _ in Ioo 0 ε, (1 : ℝ) = ε := by simp [volume_real_Ioo, hε.le]
        rw [hvol] at hle
        calc ε⁻¹ * ∫ x in Ioo 0 ε, expPowerWeight α x ≤ ε⁻¹ * ε :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε.le)
          _ = 1 := inv_mul_cancel₀ hε.ne'
      have hge : ∫ x in Ioi ε, rexp (-x ^ α) ≤ ∫ x, |hardyOp fn x| * expPowerWeight α x := by
        calc ∫ x in Ioi ε, rexp (-x ^ α) ≤ ∫ x in Ioi ε, |hardyOp fn x| * expPowerWeight α x := by
              refine setIntegral_mono_on (((integrableOn_exp_neg_const_mul_rpow hα0
                zero_lt_one).congr_fun (fun x _ => by simp) measurableSet_Ioi).mono_set
                (Ioi_subset_Ioi hε.le))
                hunt.integrableOn measurableSet_Ioi fun x hx => ?_
              have hx0 : 0 < x := lt_trans hε hx; have hval : hardyOp fn x = 1 := by
                rw [hardyOp, integral_of_le hx0.le, integral_Ioc_eq_integral_Ioo]
                have hind : EqOn fn ((Ioo 0 ε).indicator fun _ => ε⁻¹) (Ioo 0 x) :=
                  fun _ _ => by simp [fn, one_div]
                rw [setIntegral_congr_fun measurableSet_Ioo hind,
                  setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right
                  (Ioo_subset_Ioo_right hx.out.le)]
                simp [volume_real_Ioo, hε.le, mul_inv_cancel₀ hε.ne']
              simp [hval, expPowerWeight, abs_of_pos hx0]
          _ ≤ ∫ x, |hardyOp fn x| * expPowerWeight α x :=
              setIntegral_le_integral hunt (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _)
                (expPowerWeight_pos α _).le)
      exact hge.trans (hbd.trans (by nlinarith))
    have htnd : Tendsto (fun n : ℕ => ∫ x in Ioi (1 / ((n : ℝ) + 1)), rexp (-x ^ α))
        atTop (nhds C) := by
      simp_rw [← integral_indicator measurableSet_Ioi]
      have hC_eq : C = ∫ x, (Ioi (0 : ℝ)).indicator (fun y => rexp (-y ^ α)) x :=
        (integral_indicator measurableSet_Ioi).symm
      rw [hC_eq]; have hbnd : Integrable ((Ioi (0 : ℝ)).indicator fun y : ℝ => rexp (-y ^ α)) :=
        (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_neg_const_mul_rpow hα0
        zero_lt_one).congr_fun (fun x _ => by simp) measurableSet_Ioi)
      refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hbnd (fun n => ?_) ?_
      · exact ((continuous_exp.measurable.comp (measurable_id.pow_const α).neg).indicator
          measurableSet_Ioi).aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_; rw [norm_eq_abs]
        by_cases hx : x ∈ Ioi (1 / ((n : ℝ) + 1))
        · have hx0 : x ∈ Ioi (0 : ℝ) := lt_trans (by positivity) hx.out
          rw [indicator_of_mem hx, indicator_of_mem hx0, abs_of_pos (exp_pos _)]
        · rw [indicator_of_notMem hx, abs_zero]
          exact indicator_nonneg (fun _ _ => (exp_pos _).le) x
      · refine Eventually.of_forall fun x => ?_
        by_cases hx0 : x ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hx0]; obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
          have hlt : x ∈ Ioi (1 / ((n : ℝ) + 1)) := by
            change 1 / ((n : ℝ) + 1) < x; rw [div_lt_iff₀ (by positivity)]
            have h1 : 1 / x < (n : ℝ) + 1 := lt_of_lt_of_le hN
              (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
            have h2 := (div_lt_iff₀ hx0.out).mp h1; linarith
          exact (indicator_of_mem hlt (fun y : ℝ => rexp (-y ^ α))).symm
        · rw [indicator_of_notMem hx0]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
          have hnl : x ∉ Ioi (1 / ((n : ℝ) + 1)) := fun h => hx0 (lt_trans (by positivity) h.out)
          exact (indicator_of_notMem hnl (fun y : ℝ => rexp (-y ^ α))).symm
    exact le_of_tendsto htnd (Eventually.of_forall hstep)
/-- Exact sharp two-sided `L^1` Gaussian Hardy constant. -/
theorem hardy_gaussian_l1_isLeast : IsLeast (hardyAdmissibleConstants 2 1) (√π / 2) := by
  have h := hardy_expPower_l1_isLeast (by norm_num : (1 : ℝ) ≤ 2)
  have hg : Gamma (1 + 1 / (2 : ℝ)) = √π / 2 := by
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  rwa [hg] at h
/-- Exact sharp two-sided `L^1` Laplace Hardy constant. -/
theorem hardy_laplace_l1_isLeast : IsLeast (hardyAdmissibleConstants 1 1) 1 := by
  have h := hardy_expPower_l1_isLeast (le_rfl : (1 : ℝ) ≤ 1); have hg2 : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, one_mul]
  rwa [show (1 : ℝ) + 1 / 1 = 2 by norm_num, hg2] at h
private lemma ac_ibp {a b : ℝ} (hab : a ≤ b) {F G f g : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b)) (hg :
    IntegrableOn g (Ioo a b)) (hF : ∀ x ∈ Icc a b, F x = F a + ∫ t in Ioo a x, f t) (hG : ∀ x ∈ Icc
    a b, G x = G a + ∫ t in Ioo a x, g t) :
    ∫ x in Ioo a b, (f x * G x + F x * g x) = F b * G b - F a * G a := by
  have hf' : IntegrableOn f (Ioc a b) := hf.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hg' : IntegrableOn g (Ioc a b) := hg.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hii : ∀ {u : ℝ → ℝ}, IntegrableOn u (Ioc a b) → IntervalIntegrable u volume a b := fun hu =>
    ⟨hu, (Ioc_eq_empty (not_lt.mpr hab)).symm ▸ integrableOn_empty⟩
  have hcnt : ∀ {U u : ℝ → ℝ}, IntegrableOn u (Ioc a b) → (∀ x ∈ Icc a b, U x = U a + ∫ t in Ioo a
    x, u t) → ContinuousOn U (Icc a b) :=
    fun {U u} hu hU => by
      have hp : ContinuousOn (fun x => ∫ t in a..x, u t) (Icc a b) := by
        simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' (hii hu)
          (by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
      exact (continuousOn_const.add hp).congr fun x hx => by
        dsimp; rw [hU x hx, integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
  have hFc := hcnt hf' hF; have hGc := hcnt hg' hG
  have hmul : ∀ {U u : ℝ → ℝ}, ContinuousOn U (Icc a b) → IntegrableOn u (Ioo a b) →
      IntegrableOn (fun x => U x * u x) (Ioo a b) := fun {U u} hUc hu => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hUc
    exact (hu.norm.const_mul (max M 0)).mono' (((hUc.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo).mul hu.1)
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM x ⟨hx.1.le, hx.2.le⟩).trans
          (le_max_left _ _)) (norm_nonneg _))
  have hFg := hmul hFc hg
  have hfG := (hmul hGc hf).congr_fun (fun _ _ => mul_comm _ _) measurableSet_Ioo
  have hsp : ∀ {U u v : ℝ → ℝ}, ContinuousOn U (Icc a b) → IntegrableOn v (Ioo a b) → (∀ x ∈ Icc a
    b, U x = U a + ∫ t in Ioo a x, u t) → ∫ x in Ioo a b, U x * v x = U a * (∫ x in Ioo a b, v x) +
        ∫ x in Ioo a b, (∫ t in Ioo a x, u t) * v x := fun {U u v} hUc hv hU => by
    have he : EqOn (fun x => U x * v x) (fun x => U a * v x + (∫ t in Ioo a x, u t) * v x)
        (Ioo a b) := fun x hx => by dsimp; rw [hU x ⟨hx.1.le, hx.2.le⟩, add_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo he, integral_add (hv.const_mul _) (((hmul hUc
      hv).sub (hv.const_mul _)).congr_fun (fun x hx => by have := he hx; dsimp at this ⊢; linarith)
        measurableSet_Ioo), integral_const_mul]
  let μ := volume.restrict (Ioo a b)
  let H : ℝ × ℝ → ℝ := ({p : ℝ × ℝ | p.1 < p.2}).indicator fun p => f p.1 * g p.2
  have hHi : Integrable H (μ.prod μ) := (hf.mul_prod hg).indicator (isOpen_lt continuous_fst
    continuous_snd).measurableSet
  have hL : (∫ y, ∫ x, H (x, y) ∂μ ∂μ) = ∫ y in Ioo a b, (∫ x in Ioo a y, f x) * g y :=
    setIntegral_congr_fun measurableSet_Ioo fun y hy => by
      rw [← integral_mul_const, ← integral_indicator measurableSet_Ioo,
        ← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [H, indicator_apply, mem_ofPred_eq, mem_Ioo]
        by_cases h1 : a < x <;> by_cases h2 : x < y <;> by_cases h3 : x < b <;>
          simp [h1, h2, h3]; linarith [hy.2])
  have hRx : ∀ x ∈ Ioo a b, ∫ y, H (x, y) ∂μ = f x * ∫ y in Ioo x b, g y := fun x hx => by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [H, indicator_apply, mem_ofPred_eq, mem_Ioo]
      by_cases h1 : a < y <;> by_cases h2 : x < y <;> by_cases h3 : y < b <;>
        simp [h1, h2, h3]; linarith [hx.1])
  have hsum : (∫ x in Ioo a b, f x) * (∫ y in Ioo a b, g y) = (∫ y in Ioo a b, (∫ x in Ioo a y, f x)
    * g y) + ∫ x in Ioo a b, (∫ y in Ioo a x, g y) * f x := by
    rw [← hL, ← integral_prod_symm _ hHi, integral_prod _ hHi,
      setIntegral_congr_fun measurableSet_Ioo hRx, ← integral_add (hHi.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Ioo).mono hRx))
        ((hfG.sub (hf.mul_const (G a))).congr_fun (fun x hx => by
          dsimp; rw [hG x ⟨hx.1.le, hx.2.le⟩]; ring) measurableSet_Ioo),
      ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [mul_comm (∫ y in Ioo a x, g y), ← mul_add, add_comm, ← integral_Ioc_eq_integral_Ioo (x :=
      a) (y := x), ← integral_Ioc_eq_integral_Ioo (x := x) (y := b), ← integral_of_le hx.1.le,
      ← integral_of_le hx.2.le, integral_add_adjacent_intervals ⟨hg'.mono_set (Ioc_subset_Ioc_right
      hx.2.le), (Ioc_eq_empty (not_lt.mpr hx.1.le)).symm ▸ integrableOn_empty⟩ ⟨hg'.mono_set
      (Ioc_subset_Ioc_left hx.1.le), (Ioc_eq_empty (not_lt.mpr hx.2.le)).symm ▸ integrableOn_empty⟩,
      integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  rw [integral_add hfG hFg, hsp hFc hg hF, setIntegral_congr_fun measurableSet_Ioo (fun x _ =>
    mul_comm (f x) (G x)), hsp hGc hf hG, hF b ⟨hab, le_rfl⟩, hG b ⟨hab, le_rfl⟩]
  linarith
/-- Exact half-line `L^2` Gaussian Hardy-Ornstein-Uhlenbeck remainder identity. -/
theorem hardy_gaussian_l2_remainder_Ioi {f : ℝ → ℝ} (hfm : AEStronglyMeasurable f) (hf :
    IntegrableOn (fun x => (f x) ^ 2 * rexp (-x ^ 2)) (Ioi 0)) : IntegrableOn (fun x => (hardyOp f
    x) ^ 2 * rexp (-x ^ 2)) (Ioi 0) ∧ IntegrableOn (fun x => (f x - hardyOp f x / x) ^ 2 * rexp (-x
    ^ 2)) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), (f x) ^ 2 * rexp (-x ^ 2) = 2 * (∫ x in Ioi (0 : ℝ),
    (hardyOp f x) ^ 2 * rexp (-x ^ 2)) +
          ∫ x in Ioi (0 : ℝ), (f x - hardyOp f x / x) ^ 2 * rexp (-x ^ 2) := by
  let u := hardyOp f; let e : ℝ → ℝ := fun x => rexp (-x ^ 2)
  have hec : Continuous e := continuous_exp.comp (continuous_pow 2).neg
  have hf2l : ∀ b > (0 : ℝ), IntegrableOn (fun x => f x ^ 2) (Ioc 0 b) := fun b _ => ((hf.mono_set
    Ioc_subset_Ioi_self).const_mul (rexp (b ^ 2))).mono' (hfm.restrict.pow 2)
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => by
        rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_assoc, mul_comm (rexp _), mul_assoc,
          ← exp_add]
        exact le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (by nlinarith [hx.1, hx.2])))
  have hflc : ∀ b > (0 : ℝ), IntegrableOn f (Ioc 0 b) := fun b hb => ((hf2l b hb).add
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))).mono'
      hfm.restrict (ae_of_all _ fun x => by
        rw [norm_eq_abs]; dsimp; nlinarith only [sq_nonneg (|f x| - 1), sq_abs (f x)])
  have hfii : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun {a b} ha hab =>
    ⟨(hflc (b + 1) (by linarith)).mono_set
      (fun x hx => ⟨lt_of_le_of_lt ha hx.1, by linarith [hx.2]⟩),
      (Ioc_eq_empty (not_lt.mpr hab)).symm ▸ integrableOn_empty⟩
  have hust : ∀ {a x : ℝ}, 0 ≤ a → a ≤ x → u x = u a + ∫ t in Ioo a x, f t := fun ha hax => by
    simpa [u, hardyOp, integral_of_le hax, integral_Ioc_eq_integral_Ioo] using
      (integral_add_adjacent_intervals (hfii le_rfl ha) (hfii ha hax)).symm
  have huct : ContinuousOn u (Ici 0) := fun x (hx : 0 ≤ x) => ((uIcc_of_le
    (by linarith : (0 : ℝ) ≤ x + 1) ▸
      intervalIntegral.continuousOn_primitive_interval' (hfii le_rfl
        (by linarith : (0 : ℝ) ≤ x + 1))
        (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)).continuousWithinAt
        ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun y hy => ⟨hy.2, hy.1.le⟩⟩)
  have hidt : ∀ {a b : ℝ}, 0 < a → a ≤ b → (∫ x in Ioo a b, (f x - u x / x) ^ 2 * e x) + 2 * (∫ x in
    Ioo a b, u x ^ 2 * e x) + u b ^ 2 * (e b / b) =
        (∫ x in Ioo a b, f x ^ 2 * e x) + u a ^ 2 * (e a / a) := fun {a b} ha hab => by
    have hf_ab : IntegrableOn f (Ioo a b) := (hflc (b + 1) (by linarith)).mono_set fun x hx =>
      ⟨ha.trans hx.1, by linarith [hx.2]⟩
    have hu_sq : ∀ x ∈ Icc a b, u x ^ 2 = u a ^ 2 + ∫ t in Ioo a x, 2 * (f t * u t) :=
      fun x hx => by
        have hfx := hf_ab.mono_set (Ioo_subset_Ioo_right hx.2)
        have h := ac_ibp hx.1 hfx hfx (fun y hy => hust ha.le hy.1) (fun y hy => hust ha.le hy.1)
        rw [setIntegral_congr_fun measurableSet_Ioo fun t _ => show f t * u t + u t * f t = 2 * (f t
          * u t) by ring] at h
        linarith [sq (u x), sq (u a)]
    have huc : ContinuousOn u (Icc a b) := huct.mono fun _ h => ha.le.trans h.1
    have hcmul : ∀ {w g : ℝ → ℝ}, ContinuousOn w (Icc a b) → IntegrableOn g (Ioo a b) →
        IntegrableOn (fun x => g x * w x) (Ioo a b) := fun hw hg => by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
      exact (hg.norm.mul_const (max M 0)).mono' (hg.1.mul ((hw.mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hM x ⟨hx.1.le, hx.2.le⟩).trans
            (le_max_left _ _)) (norm_nonneg _))
    have hfu_ab : IntegrableOn (fun t => 2 * (f t * u t)) (Ioo a b) := (hcmul huc hf_ab).const_mul 2
    let φ : ℝ → ℝ := fun x => e x / x; let φ' : ℝ → ℝ := fun x => -(1 / x ^ 2 + 2) * e x
    have hnz : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => (lt_of_lt_of_le ha hx.1).ne'
    have hφd : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x := fun x hx => ((((hasDerivAt_pow 2
      x).neg).exp).div (hasDerivAt_id x) (hnz x hx)).congr_deriv
      (by dsimp [φ', e, Pi.neg_apply]; field_simp [hnz x hx]; ring)
    have hφc : ContinuousOn φ (Icc a b) := hec.continuousOn.div continuousOn_id hnz
    have hφ'c : ContinuousOn φ' (Icc a b) := ((continuousOn_const.div (continuousOn_pow 2) fun x hx
      => pow_ne_zero 2 (hnz x hx)).add continuousOn_const).neg.mul hec.continuousOn
    have hφ_ftc : ∀ x ∈ Icc a b, φ x = φ a + ∫ s in Ioo a x, φ' s := fun x hx => by
      have h := integral_eq_sub_of_hasDerivAt (fun s hs => hφd s
        (by rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩))
        ((hφ'c.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      rw [integral_of_le hx.1, integral_Ioc_eq_integral_Ioo] at h; linarith
    have hibp := ac_ibp hab hfu_ab ((hφ'c.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self) hu_sq hφ_ftc
    have hi_f : IntegrableOn (fun x => f x ^ 2 * e x) (Ioo a b) := hf.mono_set
      (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))
    have hi_u : IntegrableOn (fun x => u x ^ 2 * e x) (Ioo a b) := (((huc.pow 2).mul
      hec.continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hi_ux : IntegrableOn (fun x => u x ^ 2 / x ^ 2 * e x) (Ioo a b) := ((((huc.pow 2).div
      (continuousOn_pow 2) fun x hx => pow_ne_zero 2 (hnz x hx)).mul
      hec.continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hif := hcmul hφc hfu_ab
    have hi_uφ : IntegrableOn (fun x => u x ^ 2 * φ' x) (Ioo a b) := (((huc.pow 2).mul
      hφ'c).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have h1 : ∫ x in Ioo a b, (f x - u x / x) ^ 2 * e x = (∫ x in Ioo a b, f x ^ 2 * e x) -
        (∫ x in Ioo a b, 2 * (f x * u x) * φ x) + ∫ x in Ioo a b, u x ^ 2 / x ^ 2 * e x := by
      have hsub := integral_sub hi_f hif
      refine (setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_).trans ((integral_add (hi_f.sub
        hif) hi_ux).trans (congrArg (· + _) hsub))
      dsimp [Pi.sub_apply, φ]; field_simp [(ha.trans hx.1).ne']; ring
    have h2 : ∫ x in Ioo a b, (2 * (f x * u x) * φ x + u x ^ 2 * φ' x) = (∫ x in Ioo a b, 2 * (f x *
      u x) * φ x) - (∫ x in Ioo a b, u x ^ 2 / x ^ 2 * e x) -
          2 * ∫ x in Ioo a b, u x ^ 2 * e x := by
      rw [integral_add hif hi_uφ, show ∫ x in Ioo a b, u x ^ 2 * φ' x =
          -((∫ x in Ioo a b, u x ^ 2 / x ^ 2 * e x) + 2 * ∫ x in Ioo a b, u x ^ 2 * e x) from by
        rw [← integral_const_mul, ← integral_add hi_ux (hi_u.const_mul 2), ← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by dsimp [φ']; ring]; ring
    linarith
  let asq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hap : ∀ n, 0 < asq n := fun n => by dsimp [asq]; positivity
  have hal1 : ∀ n, asq n ≤ 1 := fun n => div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    (by positivity)
  have hbd0 : Tendsto (fun n => u (asq n) ^ 2 * (e (asq n) / asq n)) atTop (nhds 0) := by
    have hle : ∀ n, u (asq n) ^ 2 * (e (asq n) / asq n) ≤
        rexp 1 * ∫ t in Ioc 0 (asq n), f t ^ 2 * e t := fun n => by
      let a := asq n; have ha := hap n; have ha1 := hal1 n
      have hfi := hf.mono_set (Ioc_subset_Ioi_self (a := a))
      have hgi : IntegrableOn (fun t => rexp (t ^ 2)) (Ioc 0 a) := ((continuous_exp.comp
        (continuous_pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
      have hcs := lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 0 a))
        Real.HolderConjugate.two_two (hfm.restrict.aemeasurable.norm.mul
        hec.measurable.sqrt.aemeasurable.restrict).ennreal_ofReal (continuous_exp.comp
        (continuous_pow 2)).measurable.sqrt.aemeasurable.restrict.ennreal_ofReal
      have hsq1 : ∀ t : ℝ, ofReal (‖f t‖ * √(e t)) ^ (2 : ℝ) = ofReal (f t ^ 2 * e t) := fun t => by
        rw [ofReal_rpow_of_nonneg (by positivity) zero_le_two, rpow_two, mul_pow,
          norm_eq_abs, sq_abs, sq_sqrt (exp_pos _).le]
      have hsq2 : ∀ t : ℝ, ofReal (√(rexp (t ^ 2))) ^ (2 : ℝ) = ofReal (rexp (t ^ 2)) := fun t => by
        rw [ofReal_rpow_of_nonneg (sqrt_nonneg _) zero_le_two, rpow_two, sq_sqrt (exp_pos _).le]
      have hprod : ∀ t : ℝ, ‖f t‖ₑ = ofReal (‖f t‖ * √(e t)) *
          ofReal (√(rexp (t ^ 2))) := fun t => by
        rw [← ofReal_norm, ← ofReal_mul (by positivity), mul_assoc, ← sqrt_mul
          (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero, sqrt_one, mul_one]
      have hub := (enorm_integral_le_lintegral_enorm f).trans ((lintegral_congr hprod).trans_le hcs)
      have hub2 := ENNReal.rpow_le_rpow hub zero_le_two
      dsimp only [Pi.mul_apply, comp_apply] at hub2
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
        show (∫⁻ t in Ioc 0 a, ofReal (‖f t‖ * √(e t)) ^ (2 : ℝ)) = ∫⁻ t in Ioc 0 a, ofReal (f t ^ 2
          * e t) from lintegral_congr hsq1,
        show (∫⁻ t in Ioc 0 a, ofReal (√(rexp (t ^ 2))) ^ (2 : ℝ)) = ∫⁻ t in Ioc 0 a, ofReal (rexp
          (t ^ 2)) from lintegral_congr hsq2,
        ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ => by positivity),
        ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => (exp_pos _).le),
        ← ofReal_mul (integral_nonneg fun _ => by positivity),
        ← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        rpow_two, norm_eq_abs, sq_abs, ← integral_of_le ha.le] at hub2
      have hrl := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg fun _ => by positivity)
        (integral_nonneg fun _ => (exp_pos _).le))).mp hub2
      have hgb : ∫ t in Ioc 0 a, rexp (t ^ 2) ≤ a * rexp 1 := by
        calc ∫ t in Ioc 0 a, rexp (t ^ 2) ≤ ∫ _ in Ioc 0 a, rexp 1 :=
              setIntegral_mono_on hgi (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
                fun t ht => exp_le_exp.mpr (by nlinarith only [ht.1, ht.2, ha1])
          _ = a * rexp 1 := by
              rw [setIntegral_const, volume_real_Ioc_of_le ha.le, smul_eq_mul, sub_zero]
      calc u a ^ 2 * (e a / a) ≤ ((∫ t in Ioc 0 a, f t ^ 2 * e t) * (a * rexp 1)) * (1 / a) :=
            mul_le_mul (hrl.trans (mul_le_mul_of_nonneg_left hgb (integral_nonneg fun _ =>
              by positivity)))
              (div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) ha.le)
              (by positivity) (by positivity)
        _ = rexp 1 * ∫ t in Ioc 0 a, f t ^ 2 * e t :=
              by rw [one_div, mul_comm a (rexp 1), ← mul_assoc, mul_assoc _ a a⁻¹, mul_inv_cancel₀
              ha.ne', mul_one, mul_comm]
    refine squeeze_zero (fun _ => by positivity) hle ?_
    have htd := (tendsto_integral_of_dominated_convergence (fun t => f t ^ 2 * e t) (fun n =>
      hf.1.indicator measurableSet_Ioc) hf (fun _ => ae_of_all _ fun t =>
      (norm_indicator_le_norm_self _ t).trans_eq
      (by rw [norm_eq_abs, abs_of_nonneg (by positivity)]))
      (ae_of_all _ fun t => tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / t); filter_upwards [eventually_ge_atTop N] with n hn
        exact (indicator_of_notMem (s := Ioc 0 (asq n)) (f := fun s => f s ^ 2 * e s) fun ht => by
        have h1 : (1 : ℝ) / t < (n : ℝ) + 2 := lt_of_lt_of_le hN
          (by linarith [Nat.cast_le (α := ℝ).mpr hn])
        have h2 : asq n < t := by
          rw [one_div_lt ht.1 (by positivity)] at h1; simpa [asq, one_div] using h1
        linarith [ht.2]).symm))).const_mul (rexp 1)
    simpa [mul_zero, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
      using htd
  obtain ⟨B₀, hBa⟩ : ∃ B, ∀ n, u (asq n) ^ 2 * (e (asq n) / asq n) ≤ B := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbd0 1 zero_lt_one
    refine ⟨max 1 ((range (N + 1)).sup' Finset.nonempty_range_add_one fun n => u (asq n) ^ 2 * (e
      (asq n) / asq n)), fun n => ?_⟩
    by_cases h : n ≤ N
    · exact (Finset.le_sup' (fun k => u (asq k) ^ 2 * (e (asq k) / asq k)) (Finset.mem_range.mpr
        (Nat.lt_succ_of_le h))).trans (le_max_right _ _)
    · have := hN n (by omega); rw [dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le.trans (le_max_left _ _)
  let bsq : ℕ → ℝ := fun n => (n : ℝ) + 2; have habn : ∀ n, asq n ≤ bsq n := fun n => (hal1 n).trans
    (by dsimp [bsq]; linarith [n.cast_nonneg (α := ℝ)])
  have hint_of : ∀ {g : ℝ → ℝ}, AEStronglyMeasurable g (volume.restrict (Ioi 0)) → (∀ x ∈ Ioi (0 :
    ℝ), 0 ≤ g x) → (∀ n, IntegrableOn g (Ioo (asq n) (bsq n))) → (∀ n, ∫ x in Ioo (asq n) (bsq n), g
    x ≤ (∫ x in Ioi (0 : ℝ), f x ^ 2 * e x) + B₀) → IntegrableOn g (Ioi 0) := fun {g} hgm hg0 hgi
    hgb =>
    ⟨hgm, by
      have hsp' : ∀ x ∈ Ioi (0 : ℝ), ‖g x‖ₑ = ⨆ n : ℕ,
          (Ioo (asq n) (bsq n)).indicator (fun y => ofReal (g y)) x := fun x hx => by
        rw [enorm_eq_ofReal (hg0 x hx)]; refine le_antisymm ?_ (iSup_le fun n => by
          simp only [indicator_apply]; split_ifs <;> simp)
        obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / x) x)
        have h1 := (max_lt_iff.mp hn).1; have h2 := (max_lt_iff.mp hn).2
        have hxm : x ∈ Ioo (asq n) (bsq n) :=
          ⟨by dsimp [asq]; rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hx.out).mp h1;
                nlinarith [hx.out],
            by dsimp [bsq]; linarith⟩
        exact le_iSup_of_le n (by simp [indicator_of_mem hxm])
      unfold HasFiniteIntegral
      rw [setLIntegral_congr_fun measurableSet_Ioi hsp', lintegral_iSup' (fun n =>
        hgm.aemeasurable.ennreal_ofReal.indicator measurableSet_Ioo)
        (ae_of_all _ fun x m n hmn => indicator_le_indicator_of_subset (fun y hy => by
          have hm : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
          exact ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hy.1,
            lt_of_lt_of_le hy.2 (by dsimp [bsq]; linarith)⟩) (fun _ => zero_le) x)]
      refine lt_of_le_of_lt (iSup_le fun n => ?_) (ofReal_lt_top (r := (∫ x in Ioi (0 : ℝ), f x ^ 2
        * e x) + B₀))
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        show Ioo (asq n) (bsq n) ∩ Ioi 0 = Ioo (asq n) (bsq n) from inter_eq_self_of_subset_left
        (fun y hy => (hap n).trans hy.1), ← ofReal_integral_eq_lintegral_ofReal (hgi n)
        ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => hg0 y ((hap n).trans hy.1))]
      exact ofReal_le_ofReal (hgb n)⟩
  have hf_sub : ∀ n, ∫ x in Ioo (asq n) (bsq n), f x ^ 2 * e x ≤ ∫ x in Ioi (0 : ℝ), f x ^ 2 * e x
    := fun n => setIntegral_mono_set hf (ae_of_all _ fun _ => by positivity)
      (Eventually.of_forall fun y hy => (hap n).trans hy.1)
  have huc_Ioi : ContinuousOn u (Ioi 0) := huct.mono Ioi_subset_Ici_self
  have hut : IntegrableOn (fun x => u x ^ 2 * e x) (Ioi 0) := hint_of (((huc_Ioi.pow 2).mul
    hec.continuousOn).aestronglyMeasurable measurableSet_Ioi) (fun _ _ => by positivity)
      (fun n => ((((huct.mono fun _ h => (hap n).le.trans h.1).pow 2).mul
        hec.continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      fun n => by
        have hid := hidt (hap n) (habn n)
        have h1 : 0 ≤ ∫ x in Ioo (asq n) (bsq n), (f x - u x / x) ^ 2 * e x :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ => by positivity
        have h2 : 0 ≤ ∫ x in Ioo (asq n) (bsq n), u x ^ 2 * e x :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ => by positivity
        have h3 : 0 ≤ u (bsq n) ^ 2 * (e (bsq n) / bsq n) := mul_nonneg (sq_nonneg _) (div_nonneg
          (exp_pos _).le (by dsimp [bsq]; positivity))
        linarith [hf_sub n, hBa n]
  have hrem_int : IntegrableOn (fun x => (f x - u x / x) ^ 2 * e x) (Ioi 0) := hint_of
    (((hfm.restrict.sub ((huc_Ioi.div continuousOn_id fun _ hx => hx.out.ne').aestronglyMeasurable
    measurableSet_Ioi)).pow 2).mul hec.aestronglyMeasurable.restrict) (fun _ _ => by positivity)
      (fun n => by
        have hn0 := hap n
        have hux : ContinuousOn (fun x => u x / x) (Icc (asq n) (bsq n)) := (huct.mono fun _ h =>
          hn0.le.trans h.1).div continuousOn_id fun _ h => (lt_of_lt_of_le hn0 h.1).ne'
        exact (((hf.mono_set fun y hy => hn0.trans hy.1).add ((((hux.pow 2).mul
          hec.continuousOn).integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self)).const_mul 2).mono' (((hfm.restrict.sub ((hux.mono
          Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).pow 2).mul
          hec.aestronglyMeasurable.restrict)
          (ae_of_all _ fun x => by
            rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
            have : (f x - u x / x) ^ 2 ≤ 2 * (f x ^ 2 + (u x / x) ^ 2) := by
              nlinarith only [sq_nonneg (f x + u x / x)]
            calc (f x - u x / x) ^ 2 * e x ≤ 2 * (f x ^ 2 + (u x / x) ^ 2) * e x :=
                  mul_le_mul_of_nonneg_right this (exp_pos _).le
              _ = 2 * (f x ^ 2 * e x + (u x / x) ^ 2 * e x) := by ring))
      fun n => by
        have hid := hidt (hap n) (habn n)
        have h2 : 0 ≤ ∫ x in Ioo (asq n) (bsq n), u x ^ 2 * e x :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ => by positivity
        have h3 : 0 ≤ u (bsq n) ^ 2 * (e (bsq n) / bsq n) := mul_nonneg (sq_nonneg _) (div_nonneg
          (exp_pos _).le (by dsimp [bsq]; positivity))
        linarith [hf_sub n, hBa n]
  have hex_b : ∀ n : ℕ, ∃ b ≥ bsq n, u b ^ 2 * (e b / b) ≤ 1 / ((n : ℝ) + 1) := fun n => by
    by_contra hne
    have hall : ∀ b ≥ bsq n, 1 / ((n : ℝ) + 1) < u b ^ 2 * (e b / b) := fun b hb => lt_of_not_ge fun
      h => hne ⟨b, hb, h⟩
    have hhi := hut.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ bsq n by dsimp [bsq]; positivity))
    have : volume (Ioi (bsq n)) < ⊤ := by
      calc volume (Ioi (bsq n)) = ∫⁻ _ in Ioi (bsq n), (1 : ℝ≥0∞) := (setLIntegral_one _).symm
        _ ≤ ∫⁻ x in Ioi (bsq n), ‖u x ^ 2 * e x‖ₑ :=
            setLIntegral_mono' measurableSet_Ioi fun x hx => by
              have hbx : (n : ℝ) + 1 < x := by dsimp [bsq] at hx; linarith [hx.out]
              have h : 1 / ((n : ℝ) + 1) * x < u x ^ 2 * e x := (lt_div_iff₀
                (by linarith [n.cast_nonneg (α := ℝ)] : (0 : ℝ) < x)).mp
                  (by have := hall x hx.out.le; rwa [← mul_div_assoc] at this)
              rw [enorm_eq_ofReal (by positivity), ← ofReal_one]
              exact ofReal_le_ofReal (le_trans (by
                rw [one_div_mul_eq_div, one_le_div (by positivity)]; exact hbx.le) h.le)
        _ < ⊤ := hhi.2
    simp at this
  choose bn hbn_ge hbn_ub using hex_b
  have hte : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioi 0) → Tendsto (fun n => ∫ x in Ioo (asq n) (bn n), g
    x) atTop (nhds (∫ x in Ioi (0 : ℝ), g x)) := fun {g} hg => by
    have h := tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) (F := fun n => (Ioo (asq n)
      (bn n)).indicator g) (fun n => hg.1.indicator measurableSet_Ioo) hg.norm (fun _ => ae_of_all _
      fun x => norm_indicator_le_norm_self _ x)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / x) x)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hm : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have h1 := (max_lt_iff.mp hN).1; have h2 := (max_lt_iff.mp hN).2
        exact (indicator_of_mem (s := Ioo (asq n) (bn n)) (f := g) ⟨by
          dsimp [asq]; rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hx.out).mp h1; nlinarith [hx.out],
          lt_of_lt_of_le (by dsimp [bsq]; linarith) (hbn_ge n)⟩).symm))
    exact h.congr fun n => by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        show Ioo (asq n) (bn n) ∩ Ioi 0 = Ioo (asq n) (bn n) from inter_eq_self_of_subset_left fun y
        hy => (hap n).trans hy.1]
  have hbn_zero : Tendsto (fun n => u (bn n) ^ 2 * (e (bn n) / bn n)) atTop (nhds 0) := squeeze_zero
    (fun n => mul_nonneg (sq_nonneg _) (div_nonneg (exp_pos _).le ((hap n).trans_le ((habn n).trans
    (hbn_ge n))).le)) hbn_ub tendsto_one_div_add_atTop_nhds_zero_nat
  have hlm := tendsto_nhds_unique ((((hte hrem_int).add ((hte hut).const_mul 2)).add hbn_zero).congr
    fun n => hidt (hap n) ((habn n).trans (hbn_ge n))) ((hte hf).add hbd0)
  exact ⟨hut, hrem_int, by linarith⟩
theorem hardy_gaussian_l2_isLeast : IsLeast (hardyAdmissibleConstants 2 2) (1 / √2) := by
  have hs2 : 0 < √2 := sqrt_pos.mpr two_pos
  have hmem : (1 / √2 : ℝ) ∈ hardyAdmissibleConstants 2 2 := by
    refine ⟨by positivity, fun f hfm hf => ?_⟩
    have hsq : ∀ t : ℝ, |t| ^ (2 : ℝ) = t ^ 2 := fun t => by rw [rpow_two, sq_abs]
    have hgw : ∀ x : ℝ, expPowerWeight 2 x = rexp (-x ^ 2) := fun x => by
      simp [expPowerWeight, sq_abs]
    simp_rw [hsq, hgw] at hf ⊢
    have hfn : AEStronglyMeasurable (fun x => f (-x)) := hfm.comp_quasiMeasurePreserving
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving
    have hfng : IntegrableOn (fun x => (f (-x)) ^ 2 * rexp (-x ^ 2)) (Ioi 0) := by
      have hc := ((Measure.measurePreserving_neg volume).integrable_comp_emb (Homeomorph.neg
        ℝ).measurableEmbedding).mpr hf
      exact hc.integrableOn.congr_fun (fun x _ => by simp) measurableSet_Ioi
    obtain ⟨hu1, hr1, hid1⟩ := hardy_gaussian_l2_remainder_Ioi hfm hf.integrableOn
    obtain ⟨hu2, hr2, hid2⟩ := hardy_gaussian_l2_remainder_Ioi hfn hfng
    have hrem1 : 0 ≤ ∫ x in Ioi (0 : ℝ), (f x - hardyOp f x / x) ^ 2 * rexp (-x ^ 2) :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
    have hrem2 : 0 ≤ ∫ x in Ioi (0 : ℝ), (f (-x) - hardyOp (fun t => f (-t)) x / x) ^ 2 * rexp (-x ^
      2) := setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
    have hunt : Integrable (fun x => (hardyOp f x) ^ 2 * rexp (-x ^ 2)) := integrable_of_Ioi_and_neg
      hu1 (hu2.congr_fun (fun x _ => by simp [hardyOp_neg]) measurableSet_Ioi)
    refine ⟨hunt, ?_⟩; have hsum_le : 2 * ∫ x, (hardyOp f x) ^ 2 * rexp (-x ^ 2) ≤
        ∫ x, (f x) ^ 2 * rexp (-x ^ 2) := by
      rw [integral_Ioi_add_Iio hunt, integral_Ioi_add_Iio hf]
      have he2 : ∫ x in Ioi (0 : ℝ), (hardyOp f (-x)) ^ 2 * rexp (-(-x) ^ 2) = ∫ x in Ioi (0 : ℝ),
        (hardyOp (fun t => f (-t)) x) ^ 2 * rexp (-x ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp [hardyOp_neg]
      have hf2 : ∫ x in Ioi (0 : ℝ), (f (-x)) ^ 2 * rexp (-(-x) ^ 2) = ∫ x in Ioi (0 : ℝ), (f (-x))
        ^ 2 * rexp (-x ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp
      rw [he2, hf2]; let _ := hr1; let _ := hr2; linarith
    have hU0 : 0 ≤ ∫ x, (hardyOp f x) ^ 2 * rexp (-x ^ 2) := integral_nonneg fun _ => mul_nonneg
      (sq_nonneg _) (exp_pos _).le
    have hF0 : 0 ≤ ∫ x, (f x) ^ 2 * rexp (-x ^ 2) := integral_nonneg fun _ => mul_nonneg (sq_nonneg
      _) (exp_pos _).le
    rw [← sqrt_eq_rpow, ← sqrt_eq_rpow, one_div_mul_eq_div, le_div_iff₀ hs2, ← sqrt_mul hU0 2,
      mul_comm _ (2 : ℝ)]
    exact sqrt_le_sqrt hsum_le
  refine ⟨hmem, fun K ⟨hK0, hK⟩ => ?_⟩
  have h1_int : Integrable (fun x : ℝ => |(1 : ℝ)| ^ (2 : ℝ) * expPowerWeight 2 x) := by
    simpa using integrable_expPowerWeight two_pos
  obtain ⟨_, hbd⟩ := hK (fun _ => 1) aestronglyMeasurable_const h1_int
  have hu1 : ∀ x : ℝ, hardyOp (fun _ => (1 : ℝ)) x = x := fun x => by simp [hardyOp]
  have hF : ∫ x : ℝ, |(1 : ℝ)| ^ (2 : ℝ) * expPowerWeight 2 x = ∫ x : ℝ, rexp (-x ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simp [expPowerWeight, sq_abs])
  have hU : ∫ x : ℝ, |hardyOp (fun _ => (1 : ℝ)) x| ^ (2 : ℝ) * expPowerWeight 2 x =
      (1 / 2) * ∫ x : ℝ, rexp (-x ^ 2) := by
    have heq : (fun x : ℝ => |hardyOp (fun _ => (1 : ℝ)) x| ^ (2 : ℝ) * expPowerWeight 2 x) =
        fun x : ℝ => x ^ 2 * rexp (-x ^ 2) := by ext x; simp [hu1, expPowerWeight, sq_abs]
    rw [heq]; obtain ⟨_, _, hid⟩ := hardy_gaussian_l2_remainder_Ioi (f := fun _ => 1)
      aestronglyMeasurable_const ((integrable_expPowerWeight two_pos).integrableOn.congr_fun (fun x
      _ => by simp [expPowerWeight, sq_abs]) measurableSet_Ioi)
    have hrem0 : ∫ x in Ioi (0 : ℝ), ((1 : ℝ) - x / x) ^ 2 * rexp (-x ^ 2) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [div_self hx.out.ne']
    simp_rw [hu1, one_pow, one_mul] at hid; rw [hrem0, add_zero] at hid
    have hi_x2 : Integrable (fun x : ℝ => x ^ 2 * rexp (-x ^ 2)) :=
      (integrable_rpow_mul_expPowerWeight two_pos 2).congr (Eventually.of_forall fun x =>
      by simp [expPowerWeight, sq_abs])
    have hi_e : Integrable (fun x : ℝ => rexp (-x ^ 2)) := (integrable_expPowerWeight two_pos).congr
      (Eventually.of_forall fun x => by simp [expPowerWeight, sq_abs])
    rw [integral_Ioi_add_Iio hi_x2, integral_Ioi_add_Iio hi_e]
    simp only [even_two.neg_pow]; linarith
  have hF_pos : 0 < ∫ x : ℝ, rexp (-x ^ 2) := by
    have hg1 := integral_gaussian 1; simp only [neg_one_mul] at hg1; rw [hg1]; positivity
  rw [hF, hU, ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    sqrt_div zero_le_one, sqrt_one] at hbd
  exact le_of_mul_le_mul_right hbd (sqrt_pos.mpr hF_pos)
private lemma harP1 {g : ℝ → ℝ} (hgm : AEStronglyMeasurable g) (hg : IntegrableOn (fun x => (g x) ^
    2 * rexp (-x ^ 2)) (Ioi 0)) (hgr : IntegrableOn (fun x => (g x - hardyOp g x / x) ^ 2 * rexp (-x
    ^ 2)) (Ioi 0) volume) : ∫ x in Ioi (0 : ℝ), (g x - hardyOp g x / x) ^ 2 * rexp (-x ^ 2) = 0 ↔
      ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (Ioi 0)), g x = c := by
  constructor
  · intro h0
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _)
      (exp_pos _).le) hgr).mp h0
    have hgeq : ∀ᵐ x ∂(volume.restrict (Ioi 0)), g x = hardyOp g x / x := by
      filter_upwards [hae0] with x hx
      have hsqz : (g x - hardyOp g x / x) ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_right (exp_pos
        _).ne'
      linarith [sq_eq_zero_iff.mp hsqz]
    let c : ℝ := hardyOp g 1; refine ⟨c, ?_⟩
    have hgl : ∀ b : ℝ, 0 < b → IntegrableOn g (Ioc 0 b) := fun b _ => by
      have hg2 : IntegrableOn (fun x => (g x) ^ 2) (Ioc 0 b) := ((hg.mono_set
        Ioc_subset_Ioi_self).const_mul (rexp (b ^ 2))).mono'
          (hgm.restrict.pow 2) ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => by
            rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have he : 1 ≤ rexp (b ^ 2) * rexp (-x ^ 2) := by
              rw [← exp_add, one_le_exp_iff]; have h1 : 0 < x := hx.1; have h2 : x ≤ b := hx.2
              linarith [sq_le_sq' (by linarith : -b ≤ x) h2]
            calc (g x) ^ 2 = (g x) ^ 2 * 1 := (mul_one _).symm
              _ ≤ (g x) ^ 2 * (rexp (b ^ 2) * rexp (-x ^ 2)) :=
                  mul_le_mul_of_nonneg_left he (sq_nonneg _)
              _ = rexp (b ^ 2) * ((g x) ^ 2 * rexp (-x ^ 2)) := by ring)
      exact ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).add hg2).mono' hgm.restrict
        (Eventually.of_forall fun x => by
          simp only [Pi.add_apply, norm_eq_abs]
          nlinarith only [sq_nonneg (|g x| - 1), sq_abs (g x)])
    have hqut : ∀ {a b : ℝ}, 0 < a → a ≤ b → hardyOp g b / b = hardyOp g a / a := by
      intro a b ha hab; have hb : 0 < b := lt_of_lt_of_le ha hab
      have hstep : ∀ x ∈ Icc a b, hardyOp g x = hardyOp g a + ∫ t in Ioo a x, g t := by
        intro x hx
        have h1 : IntervalIntegrable g volume 0 a := (intervalIntegrable_iff_integrableOn_Ioc_of_le
          ha.le).mpr (hgl a ha)
        have h2 : IntervalIntegrable g volume a x := by
          rcases eq_or_lt_of_le hx.1 with rfl | hlt
          · simp
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr ((hgl x (lt_trans ha
              hlt)).mono_set (Ioc_subset_Ioc_left ha.le))
        have hadd := (integral_add_adjacent_intervals h1 h2).symm
        rwa [integral_of_le hx.1, integral_Ioc_eq_integral_Ioo] at hadd
      have hivc : ContinuousOn (fun s : ℝ => -1 / s ^ 2) (Icc a b) := continuousOn_const.div
        (continuousOn_pow 2) fun s hs => pow_ne_zero 2 (lt_of_lt_of_le ha (show a ≤ s from
        hs.1)).ne'
      have hivf : ∀ x ∈ Icc a b, (1 / x : ℝ) = 1 / a + ∫ s in Ioo a x, (-1 / s ^ 2) := by
        intro x hx
        have hfc' := integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => 1 / s) (f' := fun s : ℝ => -1
          / s ^ 2)
          (fun s hs => by
            rw [uIcc_of_le hx.1] at hs
            simpa [one_div, neg_div] using hasDerivAt_inv (lt_of_lt_of_le ha hs.1).ne')
          ((hivc.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
        rw [integral_of_le hx.1, integral_Ioc_eq_integral_Ioo] at hfc'; linarith
      have hibp := ac_ibp hab ((hgl b hb).mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left
        ha.le))) ((hivc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) hstep hivf
      have hz : ∫ x in Ioo a b, (g x * (1 / x) + hardyOp g x * (-1 / x ^ 2)) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioi_self.trans
          (Ioi_subset_Ioi ha.le)) hgeq, ae_restrict_mem measurableSet_Ioo] with x hx hxm
        have hx0 : x ≠ 0 := (lt_trans ha hxm.1).ne'
        change g x * (1 / x) + hardyOp g x * (-1 / x ^ 2) = 0; rw [hx]; field_simp [hx0]; ring
      rw [hz] at hibp; simp only [mul_one_div] at hibp; linarith
    filter_upwards [hgeq, ae_restrict_mem measurableSet_Ioi] with x hgx hx; have hx0 : 0 < x := hx
    rcases le_total x 1 with hx1 | hx1
    · exact hgx.trans ((hqut hx0 hx1).symm.trans (div_one c))
    · exact hgx.trans ((hqut zero_lt_one hx1).trans (div_one c))
  · rintro ⟨c, hc⟩; have hueq : ∀ x ∈ Ioi (0 : ℝ), hardyOp g x = c * x := fun x hx => by
      rw [hardyOp, integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_ae measurableSet_Ioo (((ae_restrict_iff' measurableSet_Ioi).mp hc).mono
        fun _ ht htm => ht htm.1)]
      simp [volume_real_Ioo, hx.out.le, mul_comm]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hc, ae_restrict_mem measurableSet_Ioi] with x hgx hx
    rw [hgx, hueq x hx, mul_div_cancel_right₀ c hx.out.ne', sub_self, zero_pow two_ne_zero,
      zero_mul]; rfl
/-- Complete `iff` classification of extremizers of the two-sided `L^2` Gaussian Hardy. -/
theorem hardy_gaussian_l2_equality_iff {f : ℝ → ℝ} (hfm : AEStronglyMeasurable f) (hf : Integrable
    (fun x => (f x) ^ 2 * rexp (-x ^ 2))) : ∫ x, (hardyOp f x) ^ 2 * rexp (-x ^ 2) = (1 / 2) * ∫ x,
    (f x) ^ 2 * rexp (-x ^ 2) ↔ ∃ c₁ c₂ : ℝ, (∀ᵐ x ∂(volume.restrict (Ioi 0)), f x = c₁) ∧
        (∀ᵐ x ∂(volume.restrict (Iio 0)), f x = c₂) := by
  have hfn : AEStronglyMeasurable (fun x => f (-x)) := hfm.comp_quasiMeasurePreserving
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hfng : IntegrableOn (fun x => (f (-x)) ^ 2 * rexp (-x ^ 2)) (Ioi 0) :=
    (((Measure.measurePreserving_neg volume).integrable_comp_emb (Homeomorph.neg
    ℝ).measurableEmbedding).mpr hf).integrableOn.congr_fun (fun _ _ => by simp) measurableSet_Ioi
  obtain ⟨hu1, hr1, hid1⟩ := hardy_gaussian_l2_remainder_Ioi hfm hf.integrableOn
  obtain ⟨hu2, hr2, hid2⟩ := hardy_gaussian_l2_remainder_Ioi hfn hfng
  have hunt : Integrable (fun x => (hardyOp f x) ^ 2 * rexp (-x ^ 2)) := integrable_of_Ioi_and_neg
    hu1 (hu2.congr_fun (fun _ _ => by simp [hardyOp_neg]) measurableSet_Ioi)
  have hsum : ∫ x, (f x) ^ 2 * rexp (-x ^ 2) = 2 * (∫ x, (hardyOp f x) ^ 2 * rexp (-x ^ 2)) + (∫ x
    in Ioi (0 : ℝ), (f x - hardyOp f x / x) ^ 2 * rexp (-x ^ 2)) + ∫ x in Ioi (0 : ℝ),
          (f (-x) - hardyOp (fun t => f (-t)) x / x) ^ 2 * rexp (-x ^ 2) := by
    rw [integral_Ioi_add_Iio hf, integral_Ioi_add_Iio hunt]
    have he2 : ∫ x in Ioi (0 : ℝ), (hardyOp f (-x)) ^ 2 * rexp (-(-x) ^ 2) = ∫ x in Ioi (0 : ℝ),
      (hardyOp (fun t => f (-t)) x) ^ 2 * rexp (-x ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp [hardyOp_neg]
    have hf2 : ∫ x in Ioi (0 : ℝ), (f (-x)) ^ 2 * rexp (-(-x) ^ 2) = ∫ x in Ioi (0 : ℝ), (f (-x)) ^
      2 * rexp (-x ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp
    rw [he2, hf2]; linarith
  have hr1n : 0 ≤ ∫ x in Ioi (0 : ℝ), (f x - hardyOp f x / x) ^ 2 * rexp (-x ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hr2n : 0 ≤ ∫ x in Ioi (0 : ℝ), (f (-x) - hardyOp (fun t => f (-t)) x / x) ^ 2 * rexp (-x ^ 2)
    := setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hngi : ∀ c : ℝ, (∀ᵐ x ∂(volume.restrict (Ioi 0)), f (-x) = c) ↔
      (∀ᵐ x ∂(volume.restrict (Iio 0)), f x = c) := fun c => by
    simp only [ae_restrict_iff' measurableSet_Ioi, ae_restrict_iff' measurableSet_Iio]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    exact ⟨fun h => by simpa using hmp.ae h, fun h => by simpa using hmp.ae h⟩
  constructor
  · intro heq; have hz1 : ∫ x in Ioi (0 : ℝ), (f x - hardyOp f x / x) ^ 2 * rexp (-x ^ 2) = 0 := by
      linarith
    have hz2 : ∫ x in Ioi (0 : ℝ),
        (f (-x) - hardyOp (fun t => f (-t)) x / x) ^ 2 * rexp (-x ^ 2) = 0 := by linarith
    obtain ⟨c₁, hc₁⟩ := (harP1 hfm hf.integrableOn hr1).mp hz1
    obtain ⟨c₂, hc₂⟩ := (harP1 hfn hfng hr2).mp hz2; exact ⟨c₁, c₂, hc₁, (hngi c₂).mp hc₂⟩
  · rintro ⟨c₁, c₂, hc₁, hc₂⟩; have hz1 := (harP1 hfm hf.integrableOn hr1).mpr ⟨c₁, hc₁⟩
    have hz2 := (harP1 hfn hfng hr2).mpr ⟨c₂, (hngi c₂).mpr hc₂⟩; linarith
private lemma integral_mul_le_lp_lq {s : Set ℝ} (hs : MeasurableSet s) {p q : ℝ} (hp : 1 < p) (hpq :
    1 / p + 1 / q = 1) {f g : ℝ → ℝ} (hfm : AEStronglyMeasurable f (volume.restrict s)) (hgm :
    AEStronglyMeasurable g (volume.restrict s)) (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 ≤ g x)
    (hfp : IntegrableOn (fun x => f x ^ p) s) (hgq : IntegrableOn (fun x => g x ^ q) s) :
    IntegrableOn (fun x => f x * g x) s ∧
      ∫ x in s, f x * g x ≤ (∫ x in s, f x ^ p) ^ (1 / p) * (∫ x in s, g x ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := one_div_pos.mp (by linarith [(div_lt_one hp0).mpr hp])
  have hc : p.HolderConjugate q := holderConjugate_iff.mpr ⟨hp, by simpa [one_div] using hpq⟩
  have hli (u : ℝ → ℝ) (hu : ∀ x ∈ s, 0 ≤ u x) (r : ℝ) (hr : 0 < r) (hi : IntegrableOn (fun x => u x
    ^ r) s) : ∫⁻ x in s, ofReal (u x) ^ r = ofReal (∫ x in s, u x ^ r) := (lintegral_congr_ae
    ((ae_restrict_mem hs).mono fun x hx => ofReal_rpow_of_nonneg (hu x hx) hr.le)).trans
    (ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem hs).mono fun x hx => rpow_nonneg (hu x
    hx) r)).symm
  have hle := (lintegral_mul_le_Lp_mul_Lq (volume.restrict s) hc hfm.aemeasurable.ennreal_ofReal
    hgm.aemeasurable.ennreal_ofReal).trans_eq
    (by
      have hIf : 0 ≤ ∫ x in s, f x ^ p := setIntegral_nonneg hs fun x hx => rpow_nonneg (hf0 x hx) p
      have hIg : 0 ≤ ∫ x in s, g x ^ q := setIntegral_nonneg hs fun x hx => rpow_nonneg (hg0 x hx) q
      rw [hli f hf0 p hp0 hfp, hli g hg0 q hq0 hgq, ofReal_rpow_of_nonneg hIf (by positivity),
        ofReal_rpow_of_nonneg hIg (by positivity),
        ← ofReal_mul (rpow_nonneg hIf _)])
  have heq : ∫⁻ x in s, ‖f x * g x‖ₑ = ∫⁻ x in s, ofReal (f x) * ofReal (g x) :=
    lintegral_congr_ae ((ae_restrict_mem hs).mono fun x hx => by
      dsimp; rw [enorm_eq_ofReal (mul_nonneg (hf0 x hx) (hg0 x hx)), ofReal_mul (hf0 x hx)])
  have hi : IntegrableOn (fun x => f x * g x) s := ⟨hfm.mul hgm, (heq ▸ hle).trans_lt ofReal_lt_top⟩
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rpow_nonneg (setIntegral_nonneg hs fun x hx
    => rpow_nonneg (hf0 x hx) p) _) (rpow_nonneg (setIntegral_nonneg hs fun x hx => rpow_nonneg (hg0
    x hx) q) _))).mp ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem hs).mono fun x hx => mul_nonneg
    (hf0 x hx) (hg0 x hx))).trans_le ((lintegral_congr_ae ((ae_restrict_mem hs).mono fun x hx =>
    ofReal_mul (hf0 x hx))).trans_le hle)
/-- Unified explicit two-sided super-exponential `L^p` Hardy inequality (`α ≥ 1`, `1 ≤ p < ∞`). -/
theorem hardy_expPower_lp_mem {α p : ℝ} (hα : 1 ≤ α) (hp : 1 ≤ p) :
    p ^ (1 / α) * Gamma (1 + 1 / α) ∈ hardyAdmissibleConstants α p := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simpa using (hardy_expPower_l1_isLeast hα).1
  have hα0 : 0 < α := zero_lt_one.trans_le hα; have hp0 : 0 < p := zero_lt_one.trans hp1
  let C : ℝ := p ^ (1 / α) * Gamma (1 + 1 / α)
  have hCp : 0 < C := mul_pos (rpow_pos_of_pos hp0 _) (Gamma_pos_of_pos (by positivity))
  let K : ℝ → ℝ := fun u => rexp (-u ^ α / p)
  have hKm : Measurable K := continuous_exp.measurable.comp (((measurable_id.pow_const
    α).neg).div_const p)
  have hKi : IntegrableOn K (Ioi 0) := (integrableOn_exp_neg_const_mul_rpow hα0 (one_div_pos.mpr
    hp0)).congr_fun (fun u _ => by dsimp [K]; congr 1; ring) measurableSet_Ioi
  have hKv : ∫ u in Ioi (0 : ℝ), K u = C := by
    let c : ℝ := p ^ (1 / α); have hc : 0 < c := rpow_pos_of_pos hp0 _
    have hsub := Measure.integral_comp_mul_left ((Ioi (0 : ℝ)).indicator K) c
    have hpre : (fun s => (Ioi (0 : ℝ)).indicator K (c * s)) =
        (Ioi (0 : ℝ)).indicator (fun s => rexp (-s ^ α)) := funext fun s => by
      by_cases hs : 0 < s
      · have hca : c ^ α = p := by
          dsimp [c]; rw [← rpow_mul hp0.le, one_div_mul_cancel hα0.ne', rpow_one]
        rw [indicator_of_mem (mem_Ioi.mpr (mul_pos hc hs)), indicator_of_mem (mem_Ioi.mpr hs)];
          dsimp [K]
        rw [mul_rpow hc.le hs.le, hca]; congr 1; field_simp [hp0.ne']
      · simp [indicator_of_notMem (show c * s ∉ Ioi (0 : ℝ) from fun h => hs
          ((mul_pos_iff_of_pos_left hc).mp h.out)), indicator_of_notMem (show s ∉ Ioi 0 from hs)]
    rw [hpre, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
      abs_of_pos (inv_pos.mpr hc), smul_eq_mul, integral_Ioi_exp_neg_rpow_eq_gamma hα0] at hsub
    have hm := congrArg (c * ·) hsub.symm; rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hm
  have hKl : ∫⁻ u in Ioi (0 : ℝ), ofReal (K u) = ofReal C := hKv ▸
    (ofReal_integral_eq_lintegral_ofReal hKi (ae_of_all _ fun _ => (exp_pos _).le)).symm
  let q : ℝ := p / (p - 1); have hq0 : 0 < q := div_pos hp0 (sub_pos.mpr hp1)
  have hpq : 1 / p + 1 / q = 1 := by dsimp [q]; field_simp [(sub_pos.mpr hp1).ne']; ring
  have hc : p.HolderConjugate q := holderConjugate_iff.mpr ⟨hp1, by simpa [one_div] using hpq⟩
  have hhlf : ∀ {f : ℝ → ℝ}, AEStronglyMeasurable f → IntegrableOn (fun x => |f x| ^ p * rexp (-x ^
    α)) (Ioi 0) → IntegrableOn (fun x => |hardyOp f x| ^ p * rexp (-x ^ α)) (Ioi 0) ∧ ∫ x in Ioi (0
    : ℝ), |hardyOp f x| ^ p * rexp (-x ^ α) ≤
          C ^ p * ∫ x in Ioi (0 : ℝ), |f x| ^ p * rexp (-x ^ α) := fun {f} hfm hf => by
    let g := hfm.mk f; have hgm : Measurable g := hfm.stronglyMeasurable_mk.measurable
    have hfg : f =ᵐ[volume] g := hfm.ae_eq_mk
    let F : ℝ → ℝ≥0∞ := fun t => ofReal (|g t| ^ p * rexp (-t ^ α))
    have hFm : Measurable F := ((hgm.norm.pow_const p).mul (continuous_exp.measurable.comp
      (measurable_id.pow_const α).neg)).ennreal_ofReal
    have hpt : ∀ x ∈ Ioi (0 : ℝ), ofReal (|hardyOp f x| ^ p * rexp (-x ^ α)) ≤ ofReal (C ^ (p - 1))
      * ∫⁻ t in Ioi (0 : ℝ),
          (Iio x).indicator (fun t => F t * ofReal (K (x - t))) t := fun x hx => by
      have hx0 : 0 < x := hx.out
      let A : ℝ → ℝ≥0∞ := fun t => ofReal (|g t| * rexp (-t ^ α / p) * rexp (-(x - t) ^ α / p ^ 2))
      let B : ℝ → ℝ≥0∞ := fun t => ofReal (rexp (-(x - t) ^ α / (p * q)))
      have h1 : ofReal (|hardyOp f x| * rexp (-x ^ α / p)) ≤ ∫⁻ t in Ioo 0 x, A t * B t := by
        rw [ofReal_mul (abs_nonneg _), show hardyOp f x = ∫ t in Ioo 0 x, g t from by
          rw [hardyOp, integral_of_le hx0.le, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_ae measurableSet_Ioo (hfg.mono fun _ h _ => h)]
        refine ((mul_le_mul_left (enorm_eq_ofReal_abs _ ▸ enorm_integral_le_lintegral_enorm g)
          _).trans_eq (lintegral_mul_const _ hgm.enorm).symm).trans (setLIntegral_mono'
          measurableSet_Ioo fun t ht => ?_)
        rw [enorm_eq_ofReal_abs, ← ofReal_mul (abs_nonneg _), ← ofReal_mul (by positivity)]
        refine ofReal_le_ofReal (by
          rw [mul_assoc |g t|, mul_assoc |g t|, ← exp_add, ← exp_add]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (abs_nonneg _)
          have hsp' : t ^ α + (x - t) ^ α ≤ x ^ α := by
            simpa using rpow_add_ge hα ht.1.le (sub_pos.mpr ht.2).le
          have hid : -(x - t) ^ α / p ^ 2 + -(x - t) ^ α / (p * q) = -(x - t) ^ α / p := by
            have : (1 : ℝ) / p ^ 2 + 1 / (p * q) = 1 / p := by
              calc (1 : ℝ) / p ^ 2 + 1 / (p * q) = (1 / p) * (1 / p + 1 / q) := by ring
                _ = 1 / p := by rw [hpq, mul_one]
            calc -(x - t) ^ α / p ^ 2 + -(x - t) ^ α / (p * q)
                = -(x - t) ^ α * (1 / p ^ 2 + 1 / (p * q)) := by ring
              _ = -(x - t) ^ α / p := by rw [this]; ring
          rw [add_assoc, hid, ← add_div, ← neg_add]
          exact div_le_div_of_nonneg_right (neg_le_neg hsp') hp0.le)
      have hB_le : ∫⁻ t in Ioo 0 x, B t ^ q ≤ ofReal C := by
        have hBq : ∀ t, B t ^ q = ofReal (K (x - t)) := fun t => by
          dsimp only [B, K]; rw [ofReal_rpow_of_nonneg (exp_pos _).le hq0.le, ← exp_mul]; congr 2;
            field_simp [hq0.ne']
        simp_rw [hBq]
        calc ∫⁻ t in Ioo 0 x, ofReal (K (x - t))
            ≤ ∫⁻ t, (Ioi (0 : ℝ)).indicator (fun u => ofReal (K u)) (x - t) := by
              rw [← lintegral_indicator measurableSet_Ioo]; exact lintegral_mono fun t => by
                by_cases ht : t ∈ Ioo 0 x
                · simp [indicator_of_mem ht, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr ht.2))]
                · simp [indicator_of_notMem ht]
          _ = ofReal C := by
              rw [lintegral_sub_left_eq_self, lintegral_indicator measurableSet_Ioi, hKl]
      have h2 := ENNReal.rpow_le_rpow (h1.trans ((lintegral_mul_le_Lp_mul_Lq _ hc (((hgm.norm.mul
        (continuous_exp.measurable.comp (((measurable_id.pow_const α).neg).div_const p))).mul
        (continuous_exp.measurable.comp ((((measurable_const.sub measurable_id).pow_const
        α).neg).div_const (p ^ 2)))).ennreal_ofReal.aemeasurable) ((continuous_exp.measurable.comp
        ((((measurable_const.sub measurable_id).pow_const α).neg).div_const (p *
        q))).ennreal_ofReal.aemeasurable)).trans (mul_le_mul_right (ENNReal.rpow_le_rpow hB_le
        (by positivity)) _))) hp0.le
      rw [ofReal_rpow_of_nonneg (by positivity) hp0.le,
        mul_rpow (abs_nonneg _) (exp_pos _).le, ← exp_mul,
        div_mul_cancel₀ _ hp0.ne', ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        show (1 / q) * p = p - 1 by dsimp [q]; field_simp [hp0.ne'],
        ofReal_rpow_of_nonneg hCp.le (sub_pos.mpr hp1).le,
        mul_comm _ (ofReal (C ^ (p - 1)))] at h2
      refine h2.trans_eq ?_; congr 1
      rw [← lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, show Iio x ∩ Ioi 0 = Ioo 0 x from
          ext fun t => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩,
        lintegral_indicator measurableSet_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      dsimp only [Pi.mul_apply, comp_apply, Pi.sub_apply, id_eq, A, F, K]
      rw [norm_eq_abs, ofReal_rpow_of_nonneg (by positivity) hp0.le,
        mul_rpow (by positivity) (exp_pos _).le,
        mul_rpow (abs_nonneg _) (exp_pos _).le, ← exp_mul, ← exp_mul,
        show (-fun u : ℝ => u ^ α) t / p * p = -t ^ α from div_mul_cancel₀ _ hp0.ne',
        show (-fun u : ℝ => (x - u) ^ α) t / p ^ 2 * p = -(x - t) ^ α / p
          by change -(x - t) ^ α / p ^ 2 * p = _; rw [sq]; field_simp [hp0.ne'], ofReal_mul (by
                                            positivity)]
    have hton : ∫⁻ x in Ioi (0 : ℝ), ofReal (|hardyOp f x| ^ p * rexp (-x ^ α)) ≤
        ofReal (C ^ p * ∫ t in Ioi (0 : ℝ), |f t| ^ p * rexp (-t ^ α)) := by
      let μ := volume.restrict (Ioi (0 : ℝ))
      let M : ℝ → ℝ → ℝ≥0∞ := fun x t => ({r : ℝ × ℝ | r.2 < r.1}).indicator (fun r => F r.2 *
        ofReal (K (r.1 - r.2))) (x, t)
      have hMm : Measurable (uncurry M) := ((hFm.comp measurable_snd).mul (hKm.ennreal_ofReal.comp
        (measurable_fst.sub measurable_snd))).indicator (isOpen_lt continuous_snd
        continuous_fst).measurableSet
      calc ∫⁻ x, ofReal (|hardyOp f x| ^ p * rexp (-x ^ α)) ∂μ
          ≤ ∫⁻ x, ofReal (C ^ (p - 1)) * ∫⁻ t, M x t ∂μ ∂μ := setLIntegral_mono' measurableSet_Ioi
            fun x hx => hpt x hx
        _ = ofReal (C ^ (p - 1)) * ∫⁻ t, ∫⁻ x, M x t ∂μ ∂μ := by
            rw [lintegral_const_mul _ (show Measurable fun x => ∫⁻ t, M x t ∂μ from
              hMm.lintegral_prod_right'), lintegral_lintegral_swap hMm.aemeasurable]
        _ = ofReal (C ^ (p - 1)) * ((∫⁻ t, F t ∂μ) * ofReal C) := by
            rw [← lintegral_mul_const _ hFm]; congr 1
            refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            have hxe : ∫⁻ x, M x t ∂μ = F t * ∫⁻ x in Ioi t, ofReal (K (x - t)) := by
              rw [← lintegral_const_mul _ (show Measurable fun x => ofReal (K (x - t)) from
                hKm.ennreal_ofReal.comp (measurable_id.sub measurable_const)), ← lintegral_indicator
                measurableSet_Ioi]
              symm; rw [← lintegral_indicator measurableSet_Ioi]; symm
              exact lintegral_congr fun x => by
                simp only [M, indicator_apply, mem_ofPred_eq, mem_Ioi]
                by_cases h1 : 0 < x <;> by_cases h2 : t < x <;>
                  simp [h1, h2]; linarith [ht.out]
            rw [hxe, show (∫⁻ x in Ioi t, ofReal (K (x - t))) = ofReal C from by
              rw [← lintegral_indicator measurableSet_Ioi, ← hKl,
                ← lintegral_indicator measurableSet_Ioi, ← lintegral_sub_right_eq_self ((Ioi (0 :
                ℝ)).indicator fun u => ofReal (K u)) t]
              exact lintegral_congr fun x => by simp [indicator_apply, sub_pos]]
        _ = ofReal (C ^ p * ∫ t in Ioi (0 : ℝ), |f t| ^ p * rexp (-t ^ α)) := by
            have hFi : ∫⁻ t, F t ∂μ = ofReal (∫ t in Ioi (0 : ℝ), |f t| ^ p * rexp (-t ^ α)) :=
              (lintegral_congr_ae ((ae_restrict_of_ae hfg).mono fun t h => by
                dsimp [F]; rw [h])).trans (ofReal_integral_eq_lintegral_ofReal hf
                (ae_of_all _ fun _ => by positivity)).symm
            have hI0 : 0 ≤ ∫ t in Ioi (0 : ℝ), |f t| ^ p * rexp (-t ^ α) :=
              integral_nonneg fun _ => by positivity
            rw [hFi, ← mul_assoc, ← ofReal_mul (rpow_nonneg hCp.le _), ← ofReal_mul (mul_nonneg
              (rpow_nonneg hCp.le _) hI0), mul_comm (C ^ (p - 1)), mul_assoc, ← rpow_add_one
              hCp.ne', sub_add_cancel, mul_comm]
    have huct : ContinuousOn (hardyOp f) (Ioi 0) := fun x hx => by
      have hb : 0 < x + 1 := by linarith [hx.out]
      have hfl : IntegrableOn f (Ioc 0 (x + 1)) := by
        have hfp : IntegrableOn (fun t => |f t| ^ p) (Ioc 0 (x + 1)) := ((hf.mono_set
          Ioc_subset_Ioi_self).const_mul (rexp ((x + 1) ^ α))).mono'
          (hfm.restrict.norm.aemeasurable.pow_const p).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
              rw [norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc,
                mul_comm (rexp _), mul_assoc, ← exp_add]
              exact le_mul_of_one_le_right (by positivity) (one_le_exp
                (by linarith [rpow_le_rpow ht.1.le ht.2 hα0.le])))
        exact ⟨hfm.restrict, ((lintegral_congr fun t => by
            simp [enorm_eq_ofReal_abs]).trans_le
          (lintegral_mul_le_Lp_mul_Lq _ hc hfm.restrict.aemeasurable.norm.ennreal_ofReal
            (aemeasurable_const (b := (1 : ℝ≥0∞))))).trans_lt (mul_lt_top
          (rpow_lt_top_of_nonneg (by positivity) ((lintegral_congr fun t => by
            dsimp; rw [ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
              ← enorm_eq_ofReal (by positivity)]).trans_lt hfp.2).ne)
          (rpow_lt_top_of_nonneg (by positivity)
            (by simp)))⟩
      have hpc : ContinuousOn (hardyOp f) (Icc 0 (x + 1)) := uIcc_of_le hb.le ▸
        intervalIntegral.continuousOn_primitive_interval' ⟨hfl, (Ioc_eq_empty (not_lt.mpr
        hb.le)).symm ▸ integrableOn_empty⟩ (by rw [uIcc_of_le hb.le]; exact ⟨le_rfl, hb.le⟩)
      exact (hpc.continuousWithinAt ⟨hx.out.le, by linarith [hx.out]⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioo 0 (x + 1), isOpen_Ioo, ⟨hx.out, by linarith [hx.out]⟩,
          fun y hy => ⟨hy.1.1.le, hy.1.2.le⟩⟩)
    have hu_i : IntegrableOn (fun x => |hardyOp f x| ^ p * rexp (-x ^ α)) (Ioi 0) :=
      ⟨((((huct.aestronglyMeasurable measurableSet_Ioi).norm.aemeasurable.pow_const
      p).aestronglyMeasurable).mul (continuous_exp.measurable.comp (measurable_id.pow_const
      α).neg).aestronglyMeasurable.restrict), ((lintegral_congr fun x => enorm_eq_ofReal
      (by positivity)).trans_le hton).trans_lt
          ofReal_lt_top⟩
    exact ⟨hu_i, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun _ => by positivity))).mp
      ((ofReal_integral_eq_lintegral_ofReal hu_i (ae_of_all _ fun _ => by positivity)).trans_le
        hton)⟩
  refine ⟨hCp.le, fun f hfm hf => ?_⟩
  have hps : ∀ {w : ℝ → ℝ}, Integrable (fun x => |w x| ^ p * expPowerWeight α x) → IntegrableOn (fun
    x => |w x| ^ p * rexp (-x ^ α)) (Ioi 0) := fun hw => hw.integrableOn.congr_fun (fun x hx =>
    by simp [expPowerWeight, abs_of_pos hx.out])
      measurableSet_Ioi
  have hfn : AEStronglyMeasurable (fun x => f (-x)) := hfm.comp_quasiMeasurePreserving
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hfn_i : Integrable (fun x => |f (-x)| ^ p * expPowerWeight α x) :=
    (((Measure.measurePreserving_neg volume).integrable_comp_emb (Homeomorph.neg
    ℝ).measurableEmbedding).mpr hf).congr (ae_of_all _ fun x => by simp [expPowerWeight])
  obtain ⟨hu1, hb1⟩ := hhlf hfm (hps hf); obtain ⟨hu2, hb2⟩ := hhlf hfn (hps hfn_i)
  have hunt : Integrable (fun x => |hardyOp f x| ^ p * expPowerWeight α x) :=
    integrable_of_Ioi_and_neg (hu1.congr_fun (fun x hx =>
    by simp [expPowerWeight, abs_of_pos hx.out]) measurableSet_Ioi)
      (hu2.congr_fun (fun x hx => by simp [expPowerWeight, abs_of_pos hx.out, hardyOp_neg])
        measurableSet_Ioi)
  refine ⟨hunt, ?_⟩
  have hcv : ∀ w : ℝ → ℝ, ∫ x in Ioi (0 : ℝ), |w x| ^ p * expPowerWeight α x = ∫ x in Ioi (0 :
    ℝ), |w x| ^ p * rexp (-x ^ α) := fun w =>
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by simp [expPowerWeight, abs_of_pos hx.out]
  have htot : ∫ x, |hardyOp f x| ^ p * expPowerWeight α x ≤
      C ^ p * ∫ x, |f x| ^ p * expPowerWeight α x := by
    rw [integral_Ioi_add_Iio hunt, integral_Ioi_add_Iio hf, mul_add, hcv (hardyOp f), hcv f, show (∫
      x in Ioi (0 : ℝ), |hardyOp f (-x)| ^ p * expPowerWeight α (-x)) = ∫ x in Ioi (0 : ℝ), |hardyOp
      (fun t => f (-t)) x| ^ p * rexp (-x ^ α) from
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          simp [expPowerWeight, abs_of_pos hx.out, hardyOp_neg],
      show (∫ x in Ioi (0 : ℝ), |f (-x)| ^ p * expPowerWeight α (-x)) = ∫ x in Ioi (0 : ℝ), |f (-x)|
        ^ p * rexp (-x ^ α) from
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          simp [expPowerWeight, abs_of_pos hx.out]]
    exact add_le_add hb1 hb2
  have h1 := rpow_le_rpow (integral_nonneg fun x => mul_nonneg (by positivity)
    (expPowerWeight_pos α x).le) htot (one_div_nonneg.mpr hp0.le)
  rwa [mul_rpow (rpow_nonneg hCp.le p) (integral_nonneg fun x => mul_nonneg (by positivity)
    (expPowerWeight_pos α x).le),
    one_div, rpow_rpow_inv hCp.le hp0.ne', ← one_div] at h1
/-- Exact sharp two-sided `L^p` Laplace Hardy constant (`α = 1`). -/
theorem hardy_laplace_lp_isLeast {p : ℝ} (hp : 1 ≤ p) :
    IsLeast (hardyAdmissibleConstants 1 p) p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp; refine ⟨?_, fun K ⟨hK0, hK⟩ => ?_⟩
  · have h := hardy_expPower_lp_mem (le_rfl : (1 : ℝ) ≤ 1) hp; have hg2 : Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one,
        one_mul]
    rwa [show (1 : ℝ) / 1 = 1 by norm_num, rpow_one,
      show (1 : ℝ) + 1 = 2 by norm_num, hg2, mul_one] at h
  · -- Test f_β(x) = exp(β x) * 1_{(0, ∞)}(x) as β ↑ 1 / p:
    by_contra hlt; have hKp : K < p := not_le.mp hlt; let δ : ℝ := (p - K) / (4 * p)
    have hδ0 : 0 < δ := div_pos (sub_pos.mpr hKp) (by positivity); have hδ1 : δ < 1 / 3 := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      linarith [hK0, hp0]
    have hKδ : K ≤ p * (1 - 3 * δ) := by
      dsimp only [δ]; have : p ≠ 0 := hp0.ne'
      have heq : p * (1 - 3 * ((p - K) / (4 * p))) = K + (p - K) / 4 := by field_simp; ring
      linarith
    have hel : ∀ c : ℝ, 0 < c → ∀ a : ℝ, 0 ≤ a → IntegrableOn (fun x : ℝ => rexp (-c * x)) (Ioi a) ∧
          ∫ x in Ioi a, rexp (-c * x) = rexp (-c * a) / c := by
      intro c hc a ha; have hint : IntegrableOn (fun x : ℝ => rexp (-c * x)) (Ioi a) :=
        ((integrableOn_exp_neg_const_mul_rpow zero_lt_one hc).congr_fun (fun x _ =>
        by simp [rpow_one]) measurableSet_Ioi).mono_set (Ioi_subset_Ioi ha)
      refine ⟨hint, ?_⟩
      have hfc' := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun x : ℝ => -rexp (-c * x) / c)
        (fun x _ => by
          have := ((Real.hasDerivAt_exp (-c * x)).comp x ((hasDerivAt_id x).const_mul
            (-c))).neg.div_const c
          exact this.congr_deriv (by field_simp))
        hint
        (by
          have ht : Tendsto (fun x : ℝ => -c * x) atTop Filter.atBot :=
            Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
          simpa using (Real.tendsto_exp_atBot.comp ht).neg.div_const c)
      rw [hfc']; ring
    have htest : ∀ η : ℝ, 0 < η → η < 1 / 2 → p * (1 - η) * (1 - 2 * η) ≤ K := by
      intro η hη0 hη1; let γ : ℝ := (1 - η ^ 2) / p
      have hη2 : η ^ 2 < 1 := by nlinarith only [hη0, hη1]
      have hγ0 : 0 < γ := div_pos (sub_pos.mpr hη2) hp0
      have h1pγ : 1 - p * γ = η ^ 2 := by dsimp [γ]; field_simp; ring
      let M : ℝ := -log η / γ
      have hM0 : 0 < M := div_pos (neg_pos.mpr (log_neg hη0 (by linarith))) hγ0
      have hexpM : rexp (-γ * M) = η := by
        dsimp [M]; rw [show -γ * (-log η / γ) = log η by field_simp,
          Real.exp_log hη0]
      let fγ : ℝ → ℝ := (Ioi 0).indicator fun x => rexp (γ * x)
      have hfγ_m : Measurable fγ := (continuous_exp.measurable.comp (measurable_id.const_mul
        γ)).indicator measurableSet_Ioi
      have hfγ_eq : (fun x => |fγ x| ^ p * expPowerWeight 1 x) =
          (Ioi 0).indicator (fun x => rexp (-(η ^ 2) * x)) := by
        ext x; by_cases hx : x ∈ Ioi (0 : ℝ)
        · dsimp only [fγ]
          rw [indicator_of_mem hx, indicator_of_mem hx, abs_of_pos (exp_pos _),
            rpow_def_of_pos (exp_pos _), log_exp, expPowerWeight, rpow_one, abs_of_pos hx.out,
            ← exp_add]
          congr 1; rw [← h1pγ]; ring
        · simp [fγ, indicator_of_notMem hx, zero_rpow hp0.ne']
      obtain ⟨hi0, hv0⟩ := hel (η ^ 2) (sq_pos_of_pos hη0) 0 le_rfl
      have hfγ_int : Integrable (fun x => |fγ x| ^ p * expPowerWeight 1 x) := by
        rw [hfγ_eq]; exact (integrable_indicator_iff measurableSet_Ioi).mpr hi0
      obtain ⟨hunt, hbd⟩ := hK fγ hfγ_m.aestronglyMeasurable hfγ_int
      have hF_val : ∫ x, |fγ x| ^ p * expPowerWeight 1 x = 1 / η ^ 2 := by
        rw [hfγ_eq, integral_indicator measurableSet_Ioi, hv0]; simp
      obtain ⟨hiM, hvM⟩ := hel (η ^ 2) (sq_pos_of_pos hη0) M hM0.le
      have hUe : ((1 - η) / γ) ^ p * (rexp (-(η ^ 2) * M) / η ^ 2) ≤
          ∫ x, |hardyOp fγ x| ^ p * expPowerWeight 1 x := by
        rw [← hvM, ← integral_const_mul]
        refine (setIntegral_mono_on (hiM.const_mul _) hunt.integrableOn measurableSet_Ioi fun x hx
          => ?_).trans (setIntegral_le_integral hunt (Eventually.of_forall fun y => mul_nonneg
          (rpow_nonneg (abs_nonneg _) p) (expPowerWeight_pos 1 y).le))
        have hx0 : 0 < x := lt_trans hM0 hx.out
        have hux : hardyOp fγ x = (rexp (γ * x) - 1) / γ := by
          rw [hardyOp, integral_of_le hx0.le]
          have hcgr : EqOn fγ (fun t => rexp (γ * t)) (Ioc 0 x) := fun t ht => indicator_of_mem ht.1
            _
          rw [setIntegral_congr_fun measurableSet_Ioc hcgr, ← integral_of_le hx0.le,
            integral_eq_sub_of_hasDerivAt (f := fun t => rexp (γ * t) / γ) (f' := fun t => rexp (γ *
            t)) (fun t _ => ((((hasDerivAt_id t).const_mul γ).exp).div_const γ).congr_deriv
            (by have hγne : γ ≠ 0 := hγ0.ne'; simp [mul_one, hγne]))
              ((continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x)]
          simp [sub_div]
        have hlow : ((1 - η) / γ) * rexp (γ * x) ≤ |hardyOp fγ x| := by
          have h1e : 1 ≤ η * rexp (γ * x) := by
            rw [← hexpM, ← exp_add, one_le_exp_iff]; nlinarith only [hx.out, hγ0]
          have hpos_rhs : 0 ≤ (rexp (γ * x) - 1) / γ := div_nonneg
            (by linarith [one_le_exp (mul_pos hγ0 hx0).le]) hγ0.le
          rw [hux, abs_of_nonneg hpos_rhs, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) hγ0.le
        have hcn : 0 ≤ (1 - η) / γ := div_nonneg (by linarith) hγ0.le
        have hpow := rpow_le_rpow (mul_nonneg hcn (exp_pos _).le) hlow hp0.le
        rw [mul_rpow hcn (exp_pos _).le, rpow_def_of_pos (exp_pos _), log_exp] at hpow
        calc ((1 - η) / γ) ^ p * rexp (-(η ^ 2) * x)
            = ((1 - η) / γ) ^ p * rexp (γ * x * p) * expPowerWeight 1 x := by
              rw [expPowerWeight, rpow_one, abs_of_pos hx0, mul_assoc, ← exp_add]
              congr 2; rw [← h1pγ]; ring
          _ ≤ |hardyOp fγ x| ^ p * expPowerWeight 1 x :=
              mul_le_mul_of_nonneg_right hpow (expPowerWeight_pos 1 x).le
      have hpos_f : 0 < (1 / η ^ 2) ^ (1 / p) := by positivity
      have hfactor : (rexp (-(η ^ 2) * M) / η ^ 2) ^ (1 / p) =
          rexp (-(η ^ 2) * M / p) * (1 / η ^ 2) ^ (1 / p) := by
        rw [div_eq_mul_one_div, mul_rpow (exp_pos _).le (by positivity),
          rpow_def_of_pos (exp_pos _), log_exp, mul_one_div]
      have hcn : 0 ≤ (1 - η) / γ := div_nonneg (by linarith) hγ0.le
      have h2 := (rpow_le_rpow (mul_nonneg (rpow_nonneg hcn p) (by positivity)) hUe
        (one_div_nonneg.mpr hp0.le)).trans hbd
      rw [hF_val, mul_rpow (rpow_nonneg hcn p) (by positivity), hfactor,
        one_div, rpow_rpow_inv hcn hp0.ne', ← one_div, ← mul_assoc] at h2
      have h3 : (1 - η) / γ * rexp (-(η ^ 2) * M / p) ≤ K := le_of_mul_le_mul_right h2 hpos_f
      have hlog : -log η ≤ 1 / η := by
        have h := log_le_sub_one_of_pos (inv_pos.mpr hη0); rw [log_inv, ← one_div] at h; linarith
      have hsmall : η ^ 2 * M / p ≤ 2 * η := by
        dsimp [M, γ]; have h1 : η ^ 2 * (-log η / ((1 - η ^ 2) / p)) / p =
            η ^ 2 * (-log η) / (1 - η ^ 2) := by
          have : 1 - η ^ 2 ≠ 0 := (sub_pos.mpr hη2).ne'; field_simp
        rw [h1, div_le_iff₀ (sub_pos.mpr hη2)]
        have hle_e : η ^ 2 * (-log η) ≤ η := (mul_le_mul_of_nonneg_left hlog (sq_nonneg η)).trans
          (le_of_eq (by field_simp))
        nlinarith
      have hexp_ge : 1 - 2 * η ≤ rexp (-(η ^ 2) * M / p) := by
        have h1 := Real.add_one_le_exp (-(η ^ 2) * M / p)
        have h2 : -(2 * η) ≤ -(η ^ 2) * M / p := by
          have : -(η ^ 2) * M / p = -(η ^ 2 * M / p) := by ring
          linarith
        linarith
      have hpg : p * (1 - η) ≤ (1 - η) / γ := by
        dsimp [γ]; rw [div_div_eq_mul_div, mul_comm (1 - η) p, le_div_iff₀ (sub_pos.mpr hη2)]
        exact mul_le_of_le_one_right (mul_nonneg hp0.le (by linarith))
          (by nlinarith only [hη0, hη1])
      exact (mul_le_mul hpg hexp_ge (by linarith)
        (div_nonneg (by linarith) hγ0.le)).trans h3
    have hfn' := htest (δ / 2) (by positivity) (by linarith)
    have : K < p * (1 - δ / 2) * (1 - δ) := by
      have hpδ : p * δ = (p - K) / 4 := by dsimp [δ]; field_simp
      linarith [mul_pos hp0 (sq_pos_of_pos hδ0)]
    linarith
/-- Exact super-exponential two-sided `L^p` Hardy threshold (`α ≥ 1`). -/
theorem hardy_expPower_lp_nonempty_iff {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) :
    (hardyAdmissibleConstants α p).Nonempty ↔ 1 ≤ α := by
  refine ⟨fun ⟨K, hK0, hK⟩ => ?_, fun h1 => ⟨_, hardy_expPower_lp_mem h1 hp⟩⟩; by_contra hlt
  have hα1 : α < 1 := not_le.mp hlt; have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hbound_R : ∀ R : ℝ, 1 ≤ R → R ^ (1 - α) * rexp (-2) ≤ K ^ p := by
    intro R hR; have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    let fR : ℝ → ℝ := (Ioo R (R + 1)).indicator fun _ => 1
    have hfR_m : Measurable fR := measurable_const.indicator measurableSet_Ioo
    have hfR_int : Integrable (fun x => |fR x| ^ p * expPowerWeight α x) := by
      refine (integrable_expPowerWeight hα).mono' ((hfR_m.norm.pow_const p).mul
        (measurable_expPowerWeight α)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _) p)
            (expPowerWeight_pos α x).le)]
          by_cases hx : x ∈ Ioo R (R + 1)
          · simp [fR, hx]
          · simp [fR, hx, zero_rpow hp0.ne', (expPowerWeight_pos α x).le])
    obtain ⟨hunt, hbd⟩ := hK fR hfR_m.aestronglyMeasurable hfR_int
    have hF_le : ∫ x, |fR x| ^ p * expPowerWeight α x ≤ rexp (-R ^ α) := by
      have heq : (fun x => |fR x| ^ p * expPowerWeight α x) =
          (Ioo R (R + 1)).indicator (expPowerWeight α) := by
        ext x; by_cases hx : x ∈ Ioo R (R + 1) <;>
          simp [fR, hx, zero_rpow hp0.ne']
      rw [heq, integral_indicator measurableSet_Ioo]
      refine (setIntegral_mono_on (integrable_expPowerWeight hα).integrableOn (integrableOn_const (C
        := rexp (-R ^ α)) (hs := by simp)) measurableSet_Ioo
        fun x hx => ?_).trans (by simp [volume_real_Ioo])
      rw [expPowerWeight, abs_of_pos (lt_trans hR0 hx.1), exp_le_exp, neg_le_neg_iff]
      exact rpow_le_rpow hR0.le hx.1.le hα.le
    let L : ℝ := R ^ (1 - α); have hL0 : 0 < L := rpow_pos_of_pos hR0 _
    have hmvt : ∀ x ∈ Ioo (R + 1) (R + 1 + L), x ^ α ≤ R ^ α + 2 := by
      intro x hx; have hdf : ∀ t ∈ Icc R x, HasDerivAt (fun s : ℝ => s ^ α) (α * t ^ (α - 1)) t :=
        fun t ht => by
          simpa using Real.hasDerivAt_rpow_const (p := α) (Or.inl (lt_of_lt_of_le hR0 ht.1).ne')
      have hdb : ∀ t ∈ Ioo R x, α * t ^ (α - 1) ≤ α * R ^ (α - 1) := fun t ht =>
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hR0 ht.1.le (by linarith)) hα.le
      have hrx : R ≤ x := by linarith [hx.1]
      have hup : x ^ α - R ^ α ≤ α * R ^ (α - 1) * (x - R) := by
        rcases eq_or_lt_of_le hrx with rfl | hrx'
        · simp
        · obtain ⟨c, hcm, hcd⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ α) (fun s => α * s ^
            (α - 1)) hrx' (continuousOn_id.rpow_const fun _ _ => Or.inr hα.le) (fun t ht => hdf t
            ⟨ht.1.le, ht.2.le⟩)
          have hcl := hdb c hcm; rw [hcd, div_le_iff₀ (sub_pos.mpr hrx')] at hcl; linarith
      have h1 : α * R ^ (α - 1) * (x - R) ≤ α * R ^ (α - 1) * (1 + L) := mul_le_mul_of_nonneg_left
        (by linarith [hx.2]) (by positivity)
      have hRL : R ^ (α - 1) * L = 1 := by dsimp [L]; rw [← rpow_add hR0]; simp
      have hRneg : R ^ (α - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hR (by linarith)
      have h2 : α * R ^ (α - 1) * (1 + L) ≤ 2 := by
        rw [mul_add, mul_one, mul_assoc, hRL, mul_one]; nlinarith
      linarith
    have hUe : L * rexp (-2) * rexp (-R ^ α) ≤ ∫ x, |hardyOp fR x| ^ p * expPowerWeight α x := by
      have hconst : ∫ _ in Ioo (R + 1) (R + 1 + L), rexp (-2) * rexp (-R ^ α) =
          L * rexp (-2) * rexp (-R ^ α) := by simp [volume_real_Ioo, hL0.le]; ring
      rw [← hconst]
      refine (setIntegral_mono_on (integrableOn_const (hs := by simp)) hunt.integrableOn
        measurableSet_Ioo fun x hx => ?_).trans
        (setIntegral_le_integral hunt (Eventually.of_forall fun y => mul_nonneg (rpow_nonneg
          (abs_nonneg _) p) (expPowerWeight_pos α y).le))
      have hx0 : 0 < x := by linarith [hR0, hx.1]
      have hux : hardyOp fR x = 1 := by
        rw [hardyOp, integral_of_le hx0.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right (show Ioo R (R + 1)
          ⊆ Ioo 0 x from fun t ht => ⟨lt_trans hR0 ht.1, lt_trans ht.2 hx.1⟩)]
        simp [volume_real_Ioo]
      rw [hux, abs_one, one_rpow, one_mul, expPowerWeight, abs_of_pos hx0, ← exp_add, exp_le_exp]
      linarith [hmvt x hx]
    have hU_nn : 0 ≤ ∫ y, |hardyOp fR y| ^ p * expPowerWeight α y := integral_nonneg fun y =>
      mul_nonneg (rpow_nonneg (abs_nonneg _) p) (expPowerWeight_pos α y).le
    have hF_nn : 0 ≤ ∫ y, |fR y| ^ p * expPowerWeight α y := integral_nonneg fun y => mul_nonneg
      (rpow_nonneg (abs_nonneg _) p) (expPowerWeight_pos α y).le
    have hpow := rpow_le_rpow (rpow_nonneg hU_nn _) hbd hp0.le
    rw [one_div, rpow_inv_rpow hU_nn hp0.ne', mul_rpow hK0 (rpow_nonneg hF_nn _),
      rpow_inv_rpow hF_nn hp0.ne'] at hpow
    have htot : L * rexp (-2) * rexp (-R ^ α) ≤ K ^ p * rexp (-R ^ α) := hUe.trans (hpow.trans
      (mul_le_mul_of_nonneg_left hF_le (rpow_nonneg hK0 p)))
    exact le_of_mul_le_mul_right htot (exp_pos _)
  let R : ℝ := max 1 (((K ^ p + 1) * rexp 2) ^ (1 / (1 - α))); have hR1 : 1 ≤ R := le_max_left _ _
  have hge := hbound_R R hR1; have hlow : K ^ p + 1 ≤ R ^ (1 - α) * rexp (-2) := by
    have h1 : ((K ^ p + 1) * rexp 2) ^ (1 / (1 - α)) ≤ R := le_max_right _ _
    have h2 := rpow_le_rpow (by positivity) h1 (sub_pos.mpr hα1).le
    rw [← rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hα1).ne',
      rpow_one] at h2
    calc K ^ p + 1 = (K ^ p + 1) * rexp 2 * rexp (-2) := by
          rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      _ ≤ R ^ (1 - α) * rexp (-2) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
  linarith
/-- Surjective enumeration of the rational numbers in `ℝ` (using countability of `ℚ`). -/
noncomputable def ratSeq (n : ℕ) : ℝ := (((exists_surjective_nat ℚ).choose n : ℚ) : ℝ)
lemma exists_ratSeq_mem_Ioo {a b : ℝ} (hab : a < b) : ∃ n : ℕ, ratSeq n ∈ Ioo a b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  obtain ⟨n, hn⟩ := (exists_surjective_nat ℚ).choose_spec q; refine ⟨n, ?_⟩; simp only [ratSeq, hn]
  exact ⟨haq, hqb⟩
/-- Borel-measurable dense-rational singularity series. -/
noncomputable def spikeSeries (s y : ℝ) : ℝ≥0∞ := ∑' n : ℕ, ofReal ((2 : ℝ) ^ (-(s + 2) * ((n : ℝ) +
    1))) * (ofReal (|y - ratSeq n| ^ s))⁻¹
/-- Everywhere strictly positive Borel tangential factor `σ_s : ℝ → (0, ∞)` dominated. -/
noncomputable def spikeFactor (s y : ℝ) : ℝ := if spikeSeries s y = ⊤ then rexp (-y ^ 2) else rexp
    (-y ^ 2) / (1 + (spikeSeries s y).toReal)
/-- Everywhere strictly positive Borel planar product weight. -/
noncomputable def spikeProductWeight (s : ℝ) (z : ℝ × ℝ) : ℝ := productWeight (spikeFactor s) z
lemma measurable_spikeSeries (s : ℝ) : Measurable (spikeSeries s) := Measurable.tsum fun n =>
    measurable_const.mul (((measurable_id.sub_const (ratSeq n)).norm.pow_const
    s).ennreal_ofReal.inv)
lemma measurable_spikeFactor (s : ℝ) : Measurable (spikeFactor s) := Measurable.ite
    (measurableSet_eq_fun (measurable_spikeSeries s) measurable_const)
    (continuous_exp.measurable.comp (measurable_id.pow_const 2).neg)
    ((continuous_exp.measurable.comp (measurable_id.pow_const 2).neg).div (measurable_const.add
    (measurable_spikeSeries s).ennreal_toReal))
lemma measurable_spikeProductWeight (s : ℝ) : Measurable (spikeProductWeight s) :=
    ((continuous_exp.measurable.comp (measurable_fst.pow_const 2).neg)).mul ((measurable_spikeFactor
    s).comp measurable_snd)
lemma spikeFactor_pos (s y : ℝ) : 0 < spikeFactor s y := by
  unfold spikeFactor; split_ifs
  · exact exp_pos _
  · exact div_pos (exp_pos _) (by linarith [toReal_nonneg (a := spikeSeries s y)])
lemma spikeFactor_le_exp (s y : ℝ) : spikeFactor s y ≤ rexp (-y ^ 2) := by
  unfold spikeFactor; split_ifs
  · exact le_rfl
  · exact div_le_self (exp_pos _).le (by linarith [toReal_nonneg (a := spikeSeries s y)])
lemma spikeProductWeight_pos (s : ℝ) (z : ℝ × ℝ) : 0 < spikeProductWeight s z := mul_pos (exp_pos _)
    (spikeFactor_pos s z.2)
lemma spikeProductWeight_le_gaussian (s : ℝ) (z : ℝ × ℝ) :
    spikeProductWeight s z ≤ gaussianWeight z := by
  unfold spikeProductWeight productWeight gaussianWeight; rw [neg_add, exp_add]
  exact mul_le_mul_of_nonneg_left (spikeFactor_le_exp s z.2) (exp_pos _).le
lemma integrable_spikeFactor (s : ℝ) : Integrable (spikeFactor s) := ((integrable_expPowerWeight
    two_pos).mono' (measurable_spikeFactor s).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [norm_eq_abs, abs_of_pos (spikeFactor_pos s y), expPowerWeight]
      simpa only [rpow_two, sq_abs] using spikeFactor_le_exp s y))
lemma integrable_spikeProductWeight (s : ℝ) : Integrable (spikeProductWeight s) := by
  have hg : Integrable (fun x : ℝ => rexp (-x ^ 2)) :=
    (integrable_expPowerWeight two_pos).congr (Eventually.of_forall fun x => by
      change expPowerWeight 2 x = rexp (-x ^ 2)
      rw [expPowerWeight, rpow_two, sq_abs])
  exact hg.mul_prod (integrable_spikeFactor s)
/-- Borel-Cantelli almost-everywhere finiteness of `spikeSeries s` for every `s ≥ 0`. -/
lemma ae_spikeSeries_ne_top {s : ℝ} (hs : 0 ≤ s) : ∀ᵐ y : ℝ, spikeSeries s y ≠ ⊤ := by
  let A : ℕ → Set ℝ := fun n => Ioo (ratSeq n - ((1 / 2 : ℝ) ^ (n + 1))) (ratSeq n + ((1 / 2 : ℝ) ^
    (n + 1)))
  have hsum_A : (∑' n : ℕ, volume (A n)) ≠ ⊤ := by
    have hvol : ∀ n : ℕ, volume (A n) = ofReal ((1 / 2 : ℝ) ^ n) := fun n => by
      dsimp only [A]; rw [volume_Ioo]; congr 1; ring
    simp_rw [hvol]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ofReal_ne_top
  have hbc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∉ A n := by
    have hlt : ∫⁻ y : ℝ, ∑' n : ℕ, (A n).indicator (fun _ => (1 : ℝ≥0∞)) y < ⊤ := by
      rw [lintegral_tsum fun _ => (measurable_const.indicator measurableSet_Ioo).aemeasurable]
      simp_rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul]
      exact lt_top_iff_ne_top.mpr hsum_A
    have hfin_ae : ∀ᵐ y : ℝ, (∑' n : ℕ, (A n).indicator (fun _ => (1 : ℝ≥0∞)) y) ≠ ⊤ := (ae_lt_top
      (Measurable.tsum fun _ => measurable_const.indicator measurableSet_Ioo) hlt.ne).mono fun _ h
      => h.ne
    filter_upwards [hfin_ae] with y hy; have ht0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy
    filter_upwards [ht0.eventually (gt_mem_nhds zero_lt_one)] with n hn hmem
    rw [indicator_of_mem hmem] at hn; exact lt_irrefl (1 : ℝ≥0∞) hn
  have hnot_rat : ∀ᵐ y : ℝ, ∀ n : ℕ, y ≠ ratSeq n := ae_all_iff.mpr fun n => compl_mem_ae_iff.mpr
    (measure_singleton (ratSeq n))
  filter_upwards [hbc, hnot_rat] with y hy hnr; rw [eventually_atTop] at hy; rcases hy with ⟨N, hN⟩
  let term : ℕ → ℝ≥0∞ := fun n => ofReal ((2 : ℝ) ^ (-(s + 2) * ((n : ℝ) + 1))) * (ofReal (|y -
    ratSeq n| ^ s))⁻¹
  change (∑' n : ℕ, term n) ≠ ⊤; have hle_tot : (∑' n : ℕ, term n) ≤ (∑ n ∈ range N, term n) +
      ∑' k : ℕ, ofReal ((1 / 4 : ℝ) ^ (k + 1)) := by
    rw [ENNReal.tsum_eq_iSup_sum]; refine iSup_le fun F => ?_
    rw [← Finset.sum_filter_add_sum_filter_not F (fun n => n < N)]
    refine add_le_add (Finset.sum_le_sum_of_subset fun n hn => Finset.mem_range.mpr
      (Finset.mem_filter.mp hn).2) ?_
    have hpt : ∀ n ∈ F.filter (fun n => ¬n < N),
        term n ≤ ofReal ((1 / 4 : ℝ) ^ (n + 1)) := fun n hn => by
      have hnN : N ≤ n := not_lt.mp (Finset.mem_filter.mp hn).2
      have hge : (1 / 2 : ℝ) ^ (n + 1) ≤ |y - ratSeq n| := not_lt.mp fun hlt => hN n hnN
        ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
      have hd : 0 < |y - ratSeq n| ^ s := rpow_pos_of_pos (lt_of_lt_of_le hpos2 hge) s
      dsimp only [term]; rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hd]
      refine ofReal_le_ofReal ((div_le_div_of_nonneg_left (rpow_nonneg zero_le_two _)
        (rpow_pos_of_pos hpos2 s) (rpow_le_rpow hpos2.le hge hs)).trans_eq ?_)
      have h2 : ((1 / 2 : ℝ) ^ (n + 1)) ^ s = (2 : ℝ) ^ (-s * ((n : ℝ) + 1)) := by
        rw [one_div, inv_pow, ← rpow_natCast (2 : ℝ), ← rpow_neg_one, ← rpow_mul zero_le_two,
          ← rpow_mul zero_le_two]; push_cast; congr 1; ring
      rw [h2, ← rpow_sub two_pos,
        show -(s + 2) * ((n : ℝ) + 1) - -s * ((n : ℝ) + 1) = (-2 : ℝ) * ((n : ℝ) + 1) by ring,
        rpow_mul zero_le_two, show (2 : ℝ) ^ (-2 : ℝ) = (1 / 4 : ℝ) by
          rw [rpow_neg zero_le_two]; norm_num, ← Nat.cast_succ, rpow_natCast]
    exact (sum_le_sum hpt).trans (ENNReal.sum_le_tsum _)
  refine ne_top_of_le_ne_top ?_ hle_tot
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun n _ => ?_, ?_⟩
  · refine mul_ne_top ofReal_ne_top ?_; rw [ENNReal.inv_ne_top]
    exact (ofReal_pos.mpr (rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hnr n))) s)).ne'
  · have hsum4 : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) := (summable_geometric_of_lt_one
      (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => pow_nonneg (by norm_num) _) hsum4]
    exact ofReal_ne_top
/-- Pointwise a.e. -/
lemma ae_spikeFactor_le {s : ℝ} (hs : 0 < s) : ∀ᵐ y : ℝ, ∀ n : ℕ,
      spikeFactor s y ≤ (2 : ℝ) ^ ((s + 2) * ((n : ℝ) + 1)) * |y - ratSeq n| ^ s := by
  filter_upwards [ae_spikeSeries_ne_top hs.le] with y hfn' n
  by_cases hyr : y = ratSeq n
  · exfalso; apply hfn'
    have hterm : ofReal ((2 : ℝ) ^ (-(s + 2) * ((n : ℝ) + 1))) * (ofReal (|y - ratSeq n| ^ s))⁻¹ ≤
      spikeSeries s y := by
        let f : ℕ → ℝ≥0∞ := fun m => ofReal ((2 : ℝ) ^ (-(s + 2) * ((m : ℝ) + 1))) *
          (ofReal (|y - ratSeq m| ^ s))⁻¹
        simpa only [spikeSeries, f] using ENNReal.le_tsum (f := f) n
    have hc : ofReal ((2 : ℝ) ^ (-(s + 2) * ((n : ℝ) + 1))) ≠ 0 := (ofReal_pos.mpr (rpow_pos_of_pos
      two_pos _)).ne'
    simp only [hyr, sub_self, abs_zero, zero_rpow hs.ne', ofReal_zero, ENNReal.inv_zero,
      ENNReal.mul_top hc, top_le_iff] at hterm
    simpa only [hyr] using hterm
  · have hd : 0 < |y - ratSeq n| := abs_pos.mpr (sub_ne_zero.mpr hyr)
    have hds : 0 < |y - ratSeq n| ^ s := rpow_pos_of_pos hd s
    have hterm : ofReal ((2 : ℝ) ^ (-(s + 2) * ((n : ℝ) + 1))) * (ofReal (|y - ratSeq n| ^ s))⁻¹ ≤
      spikeSeries s y := by
        let f : ℕ → ℝ≥0∞ := fun m => ofReal ((2 : ℝ) ^ (-(s + 2) * ((m : ℝ) + 1))) *
          (ofReal (|y - ratSeq m| ^ s))⁻¹
        simpa only [spikeSeries, f] using ENNReal.le_tsum (f := f) n
    have hval : ofReal ((2 : ℝ) ^ (-(s + 2) * ((n : ℝ) + 1)) / |y - ratSeq n| ^ s) ≤
        spikeSeries s y := by rwa [ENNReal.ofReal_div_of_pos hds, div_eq_mul_inv]
    have htr : (2 : ℝ) ^ (-(s + 2) * ((n : ℝ) + 1)) / |y - ratSeq n| ^ s ≤
        (spikeSeries s y).toReal := by
      have := (toReal_le_toReal ofReal_ne_top hfn').mpr hval
      rwa [toReal_ofReal (by positivity)] at this
    have hpo : 0 < (2 : ℝ) ^ (-(s + 2) * ((n : ℝ) + 1)) / |y - ratSeq n| ^ s := by positivity
    unfold spikeFactor; rw [if_neg hfn']
    calc rexp (-y ^ 2) / (1 + (spikeSeries s y).toReal)
        ≤ 1 / ((2 : ℝ) ^ (-(s + 2) * ((n : ℝ) + 1)) / |y - ratSeq n| ^ s) := by
          refine (div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
            (by linarith [toReal_nonneg (a := spikeSeries s y)])).trans ?_
          exact one_div_le_one_div_of_le hpo (by linarith)
      _ = (2 : ℝ) ^ ((s + 2) * ((n : ℝ) + 1)) * |y - ratSeq n| ^ s := by
          rw [one_div_div, div_eq_mul_inv, mul_comm,
            show -(s + 2) * ((n : ℝ) + 1) = -((s + 2) * ((n : ℝ) + 1)) by ring,
            rpow_neg zero_le_two, inv_inv]
/-- Local non-integrability of `(spikeFactor s y)^{-1/(p-1)}` on every nonempty open interval. -/
theorem lintegral_spikeFactor_inv_eq_top {s p : ℝ} (hp : 1 < p) (hsp : p - 1 ≤ s) {a b : ℝ} (hab : a
    < b) :
    ∫⁻ y in Ioo a b, ofReal ((spikeFactor s y) ^ (-1 / (p - 1))) = ⊤ := by
  have hs0 : 0 < s := lt_of_lt_of_le (sub_pos.mpr hp) hsp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨n, hn⟩ := exists_ratSeq_mem_Ioo hab; let r := ratSeq n; let δ : ℝ := min 1 (b - r)
  have hδ : 0 < δ := lt_min zero_lt_one (sub_pos.mpr hn.2); have hδ1 : δ ≤ 1 := min_le_left _ _
  let c : ℝ := ((2 : ℝ) ^ ((s + 2) * ((n : ℝ) + 1))) ^ (-1 / (p - 1))
  have hc : 0 < c := rpow_pos_of_pos (rpow_pos_of_pos two_pos _) _; by_contra hne
  have hlt_top : ∫⁻ y in Ioo a b, ofReal ((spikeFactor s y) ^ (-1 / (p - 1))) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  let M : ℝ := (∫⁻ y in Ioo a b, ofReal ((spikeFactor s y) ^ (-1 / (p - 1)))).toReal
  have hlog_le : ∀ ε : ℝ, 0 < ε → ε < δ → c * (log δ - log ε) ≤ M := by
    intro ε hε hεδ; have hsub : Ioo (r + ε) (r + δ) ⊆ Ioo a b := fun y hy =>
      ⟨by have := hn.1; have := hy.1; linarith,
       by have : δ ≤ b - r := min_le_right 1 (b - r); have := hy.2; linarith⟩
    have hmono : ∫⁻ y in Ioo (r + ε) (r + δ), ofReal (c * (y - r)⁻¹) ≤
        ∫⁻ y in Ioo a b, ofReal ((spikeFactor s y) ^ (-1 / (p - 1))) := by
      refine (setLIntegral_mono_ae' measurableSet_Ioo ?_).trans (lintegral_mono_set hsub)
      filter_upwards [ae_spikeFactor_le hs0] with y hy hym
      have hd0 : 0 < y - r := by linarith [hym.1]
      have hd1 : y - r ≤ 1 := by linarith [hym.2, hδ1]
      have hsf_le := hy n; rw [abs_of_pos hd0] at hsf_le
      have hneg_exp : -1 / (p - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hp1.le
      have hpow := rpow_le_rpow_of_nonpos (spikeFactor_pos s y) hsf_le hneg_exp
      have hb0 : 0 ≤ (2 : ℝ) ^ ((s + 2) * ((n : ℝ) + 1)) := (rpow_pos_of_pos two_pos _).le
      rw [mul_rpow hb0 (rpow_pos_of_pos hd0 s).le, ← rpow_mul hd0.le] at hpow
      have hexp : s * (-1 / (p - 1)) ≤ -1 := by
        have : s * (-1 / (p - 1)) = -(s / (p - 1)) := by ring
        rw [this, neg_le_neg_iff, one_le_div hp1]; exact hsp
      have hrp : (y - r)⁻¹ ≤ (y - r) ^ (s * (-1 / (p - 1))) := by
        rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_ge hd0 hd1 hexp
      exact ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hrp hc.le).trans hpow)
    have hint_inv : IntegrableOn (fun y : ℝ => c * (y - r)⁻¹) (Ioo (r + ε) (r + δ)) :=
      (ContinuousOn.integrableOn_compact isCompact_Icc (continuousOn_const.mul ((continuousOn_id.sub
      continuousOn_const).inv₀ fun y (hy : y ∈ Icc (r + ε) (r + δ)) => sub_ne_zero.mpr (ne_of_gt
      (lt_of_lt_of_le (lt_add_of_pos_right r hε) hy.1))))).mono_set Ioo_subset_Icc_self
    have hel : ∫ y in Ioo (r + ε) (r + δ), c * (y - r)⁻¹ = c * (log δ - log ε) := by
      have hci : IntervalIntegrable (fun y : ℝ => (y - r)⁻¹) volume (r + ε) (r + δ) :=
        (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun y (hy : y ∈ Icc (r + ε) (r +
        δ)) => sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (lt_add_of_pos_right r hε)
        hy.1))).intervalIntegrable_of_Icc (by linarith)
      have hfc' : ∫ y in (r + ε)..(r + δ), (y - r)⁻¹ = log (r + δ - r) - log (r + ε - r) :=
        integral_eq_sub_of_hasDerivAt (f := fun y => log (y - r)) (f' := fun y => (y - r)⁻¹)
          (fun y hy => by
            rw [uIcc_of_le (by linarith)] at hy; have hne : y - r ≠ 0 := by linarith [hy.1, hε]
            exact ((Real.hasDerivAt_log hne).comp y ((hasDerivAt_id y).sub_const r)).congr_deriv
              (mul_one _)) hci
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← integral_of_le (by linarith), hfc']
      simp
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => by
        have : 0 < y - r := by linarith [hy.1]
        positivity), hel] at hmono
    have htr := (toReal_le_toReal ofReal_ne_top hlt_top.ne).mpr hmono
    rwa [toReal_ofReal (mul_nonneg hc.le (sub_nonneg.mpr (log_le_log hε hεδ.le)))] at htr
  let ε : ℝ := min (δ / 2) (δ * rexp (-(|M| + 1) / c))
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hbd := hlog_le ε hε0 hεδ; have hle_log : log ε ≤ log δ - (|M| + 1) / c := by
    have h1 := log_le_log hε0 (min_le_right (δ / 2) (δ * rexp (-(|M| + 1) / c)))
    rw [log_mul hδ.ne' (exp_pos _).ne', log_exp, neg_div] at h1; linarith
  have hge : |M| + 1 ≤ c * (log δ - log ε) := by
    have h1 : (|M| + 1) / c ≤ log δ - log ε := by linarith
    calc |M| + 1 = c * ((|M| + 1) / c) := by field_simp
      _ ≤ c * (log δ - log ε) := mul_le_mul_of_nonneg_left h1 hc.le
  linarith [le_abs_self M]
private lemma iter2 {s : Set ℝ} (hs : IsClosed s) {φ : ℝ → ℝ}
    (h0 : ∀ t ∉ s, φ t = 0) (r : ℕ) {t : ℝ} (ht : t ∉ s) : deriv^[r] φ t = 0 := by
  have hev : ∀ i, deriv^[i] φ =ᶠ[nhds t] 0 := fun i => by
    induction i with
    | zero => exact eventually_of_mem (hs.isOpen_compl.mem_nhds ht) h0
    | succ i ih =>
      rw [iterate_succ_apply']
      exact ih.deriv.trans (EventuallyEq.of_eq (funext fun u => deriv_const u 0))
  exact (hev r).self_of_nhds
private lemma exists_smooth_step : ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ t ≤ (0 : ℝ), θ t = 0) ∧
    (∀ t ≥ (1 : ℝ), θ t = 1) ∧ (∀ t : ℝ, 0 ≤ θ t ∧ θ t ≤ 1) ∧ (∀ r : ℕ, 1 ≤ r → ∀ t ∉ Ioo (0 : ℝ) 1,
    deriv^[r] θ t = 0) ∧ (∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |deriv^[r] θ t| ≤ B) := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : ℝ → ℝ := b.normed volume; have hfz : ∀ s ∉ Ioo (0 : ℝ) 1, f s = 0 := fun s hs => by
    have : s ∉ support f := fun hm => by
      rw [b.support_normed_eq, mem_ball, dist_eq, abs_lt] at hm; exact hs ⟨by linarith, by linarith⟩
    exact notMem_support.mp this
  have hfi : ∫ s in 0..1, f s = 1 := by
    refine (integral_of_le zero_le_one).trans (Eq.trans ?_ (b.integral_normed (μ := volume)))
    rw [← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (ae_of_all _ fun s => by
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem hs]
      · exact (indicator_of_notMem hs _).trans (hfz s fun h => hs (Ioo_subset_Ioc_self h)).symm)
  let θ : ℝ → ℝ := fun t => ∫ s in 0..t, f s
  have hdθ : ∀ t, HasDerivAt θ (f t) t := fun t => ((b.contDiff_normed : ContDiff ℝ (⊤ : ℕ∞)
    f).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hcdi : ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ i, ContDiff ℝ (⊤ : ℕ∞) (deriv^[i] φ) :=
    fun hφ i => by
      induction i with
      | zero => exact hφ
      | succ i ih =>
        rw [iterate_succ_apply']
        exact contDiff_infty.mpr fun m => ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mp
          (contDiff_infty.mp ih (m + 1))).2.2
  have hcd : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_infty.mpr fun m =>
    ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr ⟨fun t => (hdθ t).differentiableAt, by simp,
      by rw [show deriv θ = f from funext fun t => (hdθ t).deriv]
         exact contDiff_infty.mp (b.contDiff_normed : ContDiff ℝ (⊤ : ℕ∞) f) m⟩).of_le
           (Nat.cast_le.mpr m.le_succ)
  have h0 : ∀ t ≤ (0 : ℝ), θ t = 0 := fun t ht => by
    dsimp only [θ]; rw [integral_symm t 0, integral_of_le ht,
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => hfz s fun hm =>
      by linarith [hm.1, hs.2], neg_zero]
  have h1 : ∀ t ≥ (1 : ℝ), θ t = 1 := fun t ht => by
    dsimp only [θ]; rw [← integral_add_adjacent_intervals ((b.contDiff_normed : ContDiff ℝ (⊤ : ℕ∞)
      f).continuous.intervalIntegrable 0 1) ((b.contDiff_normed : ContDiff ℝ (⊤ : ℕ∞)
      f).continuous.intervalIntegrable 1 t), hfi, integral_of_le ht,
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => hfz s fun hm =>
      by linarith [hm.2, hs.1], add_zero]
  have h01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1 := fun t => by
    rcases le_total t 0 with ht | ht
    · simp [h0 t ht]
    · rcases le_total 1 t with ht1 | ht1
      · simp [h1 t ht1]
      · exact ⟨intervalIntegral.integral_nonneg ht fun s _ => b.nonneg_normed s, hfi ▸
          intervalIntegral.integral_mono_interval le_rfl ht ht1 (ae_of_all _ fun s =>
          b.nonneg_normed s) ((b.contDiff_normed : ContDiff ℝ (⊤ : ℕ∞)
          f).continuous.intervalIntegrable 0 1)⟩
  have hvan : ∀ r, 1 ≤ r → ∀ t ∉ Ioo (0 : ℝ) 1, deriv^[r] θ t = 0 := fun r hr t ht => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [iterate_succ_apply, show deriv θ = f from funext fun s => (hdθ s).deriv]
    have hfc : ∀ s ∉ Icc (0 : ℝ) 1, f s = 0 := fun s hs => hfz s (Ioo_subset_Icc_self.mt hs)
    by_cases hc : t ∈ Icc (0 : ℝ) 1
    · refine tendsto_nhds_unique (((hcdi (b.contDiff_normed : ContDiff ℝ (⊤ : ℕ∞) f)
        j).continuous.tendsto t).comp (show Tendsto (fun n : ℕ => t + (if t = 0 then -1 else 1) /
        ((n : ℝ) + 1)) atTop (nhds t) from by
          simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (if t = 0
            then (-1 : ℝ) else 1)).const_add t))
        (tendsto_const_nhds.congr fun n => (iter2 isClosed_Icc hfc j fun hm => ?_).symm)
      have hd : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      by_cases he : t = 0
      · have h1 := hm.1; dsimp only at h1; rw [if_pos he, he, zero_add, neg_div] at h1; linarith
      · have ht1 : t = 1 := le_antisymm hc.2 (not_lt.mp fun h2 => ht ⟨lt_of_le_of_ne hc.1 (Ne.symm
          he), h2⟩)
        have h2 := hm.2; dsimp only at h2; rw [if_neg he, ht1] at h2; linarith
    · exact iter2 isClosed_Icc hfc j hc
  refine ⟨θ, hcd, h0, h1, h01, hvan, fun r => ?_⟩; rcases r with _ | r
  · exact ⟨1, zero_le_one, fun t => by simp [abs_of_nonneg (h01 t).1, (h01 t).2]⟩
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) (hcdi hcd (r +
      1)).continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact ((norm_eq_abs _).symm.trans_le (hM t ⟨ht.1.le, ht.2.le⟩)).trans (le_max_left _ _)
    · rw [hvan (r + 1) r.succ_pos t ht, abs_zero]; exact le_max_right _ _
/-- Spike-centered smooth interval cutoff lemma. -/
lemma exists_spike_cutoff {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) {a b η ε : ℝ} (hη0 : 0 < η) (hη
    : 2 * η < b - a) (hε : 0 < ε) : ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ y ∉ Ioo a b, χ y = 0) ∧
    (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y ∈ Icc (a + η) (b - η), χ y = 1) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ k → ∫ y, |deriv^[r] χ y| ^ p * spikeFactor ((k : ℝ) * p) y < ε) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hit_cd : ∀ {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ∀ j, ContDiff ℝ (⊤ : ℕ∞) (deriv^[j] g) := by
    intro g hg j; induction j with
    | zero => exact hg
    | succ j ih =>
      exact iterate_succ_apply' deriv j g ▸ contDiff_infty.mpr fun m => (contDiff_succ_iff_deriv.mp
        (ih.of_le (show ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) from WithTop.coe_le_coe.mpr
        le_top))).2.2
  let s : ℝ := (k : ℝ) * p
  have hs0 : 0 < s := mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans_le hk)) hp0
  obtain ⟨θ, hθc, hθ0, hθ1, hθ01, _, hθ_bdd⟩ := exists_smooth_step; choose B hB0 hB using hθ_bdd
  let BM : ℝ := (range (k + 1)).sup' Finset.nonempty_range_add_one B
  have hBM : ∀ r ≤ k, B r ≤ BM := fun r hr => Finset.le_sup' B (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hr))
  have hBM0 : 0 ≤ BM := (hB0 0).trans (hBM 0 (Nat.zero_le k))
  obtain ⟨n₁, hn₁⟩ := exists_ratSeq_mem_Ioo (show a < a + η by linarith)
  obtain ⟨n₂, hn₂⟩ := exists_ratSeq_mem_Ioo (show b - η < b by linarith)
  let cf : ℕ → ℝ := fun n => (2 : ℝ) ^ ((s + 2) * ((n : ℝ) + 1))
  let K : ℝ := (BM + 1) ^ p * (2 : ℝ) ^ s * (cf n₁ + cf n₂)
  have hK0 : 0 < K := by dsimp [K, cf]; positivity
  let r₁ := ratSeq n₁; let r₂ := ratSeq n₂
  let τ : ℝ := min (min (1 / 2) (ε / (2 * K))) (min ((a + η - r₁) / 3) ((b - r₂) / 3))
  have hτ0 : 0 < τ := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by linarith [hn₁.2]) (by linarith [hn₂.2]))
  have hτ1 : τ ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (by norm_num)
  have hr₁_ub : r₁ + 2 * τ < a + η := by
    have : τ ≤ (a + η - r₁) / 3 := (min_le_right _ _).trans (min_le_left _ _); linarith [hn₁.2]
  have hr₂u : r₂ + 2 * τ < b := by
    have : τ ≤ (b - r₂) / 3 := (min_le_right _ _).trans (min_le_right _ _); linarith [hn₂.2]
  have hsep : r₁ + 2 * τ < r₂ + τ := by linarith [hn₂.1]
  let χ₁ : ℝ → ℝ := fun y => θ ((y - (r₁ + τ)) / τ)
  let χ₂ : ℝ → ℝ := fun y => 1 - θ ((y - (r₂ + τ)) / τ); let χ : ℝ → ℝ := fun y => χ₁ y * χ₂ y
  have hsc : ∀ c r y, deriv^[r] (fun u => θ ((u - c) / τ)) y = τ⁻¹ ^ r * deriv^[r] θ ((y - c) / τ)
    := by
    intro c r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro y; rw [iterate_succ_apply', funext ih, iterate_succ_apply']
      exact (((((hit_cd hθc r).differentiable (by simp) _).hasDerivAt.comp y
        (((hasDerivAt_id y).sub_const c).div_const τ)).const_mul (τ⁻¹ ^ r)).deriv).trans
        (by dsimp only [id_eq]; rw [div_eq_mul_inv]; ring)
  have hχc : ContDiff ℝ (⊤ : ℕ∞) χ := (hθc.comp ((contDiff_id.sub contDiff_const).div_const τ)).mul
    (contDiff_const.sub (hθc.comp ((contDiff_id.sub contDiff_const).div_const τ)))
  refine ⟨χ, hχc, fun y hy => ?_, fun y => ?_, fun y hy => ?_, fun r hr1 hrk => ?_⟩
  · rcases le_or_gt y a with hya | hya
    · dsimp [χ, χ₁]; rw [hθ0 _ (div_nonpos_of_nonpos_of_nonneg
        (by dsimp [r₁]; linarith [hn₁.1, hτ0]) hτ0.le), zero_mul]
    · dsimp [χ, χ₂]; rw [hθ1 _ ((one_le_div hτ0).mpr
        (by have := not_lt.mp fun h => hy ⟨hya, h⟩; linarith [hr₂u])), sub_self, mul_zero]
  · have h1 := hθ01 ((y - (r₁ + τ)) / τ); have h2 := hθ01 ((y - (r₂ + τ)) / τ)
    exact ⟨mul_nonneg h1.1 (by linarith), mul_le_one₀ h1.2 (by linarith) (by linarith)⟩
  · dsimp [χ, χ₁, χ₂]; rw [hθ1 _ ((one_le_div hτ0).mpr (by linarith [hy.1, hr₁_ub])),
      hθ0 _ (div_nonpos_of_nonpos_of_nonneg (by dsimp [r₂]; linarith [hy.2, hn₂.1, hτ0]) hτ0.le),
        sub_zero, mul_one]
  · have hevi : ∀ {g : ℝ → ℝ} {y}, χ =ᶠ[nhds y] g → deriv^[r] χ y = deriv^[r] g y := by
      intro g y h; have : ∀ j, deriv^[j] χ =ᶠ[nhds y] deriv^[j] g := fun j => by
        induction j with | zero => exact h | succ j ih => simpa only [iterate_succ_apply'] using
          ih.deriv
      exact (this r).self_of_nhds
    have hbd₁ : ∀ y ∈ Ioo (r₁ + τ) (r₁ + 2 * τ), |deriv^[r] χ y| ≤ BM * τ⁻¹ ^ r := fun y hy => by
      rw [hevi (mem_of_superset (Iio_mem_nhds (hy.2.trans hsep)) fun u hu => show χ u = χ₁ u by
        dsimp only [χ, χ₂]; rw [hθ0 _ (div_nonpos_of_nonpos_of_nonneg
          (by have : u < r₂ + τ := hu; linarith) hτ0.le), sub_zero, mul_one]),
        hsc (r₁ + τ) r y, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hτ0) r), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hB r _).trans (hBM r hrk)) (by positivity)
    have hbd₂ : ∀ y ∈ Ioo (r₂ + τ) (r₂ + 2 * τ), |deriv^[r] χ y| ≤ BM * τ⁻¹ ^ r := fun y hy => by
      have hneg : ∀ i (g : ℝ → ℝ), deriv^[i] (fun u => -g u) = fun u => -deriv^[i] g u := fun i =>
        by
        induction i with
        | zero => intro _; rfl
        | succ i ih => intro g; ext u; rw [iterate_succ_apply', ih, iterate_succ_apply']; exact
            deriv.neg
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hr1
      have hd2 : deriv^[r] χ₂ y = -deriv^[r] (fun u => θ ((u - (r₂ + τ)) / τ)) y := by
        rw [hj, iterate_succ_apply, show deriv χ₂ = fun u => -deriv (fun w => θ ((w - (r₂ + τ)) /
          τ)) u from funext fun _ => deriv_const_sub _, hneg, ← iterate_succ_apply]
      rw [hevi (mem_of_superset (Ioi_mem_nhds (hsep.trans hy.1)) fun u hu => show χ u = χ₂ u by
        dsimp only [χ, χ₁]; rw [hθ1 _ ((one_le_div hτ0).mpr
          (by have : r₁ + 2 * τ < u := hu; linarith)), one_mul]), hd2, abs_neg,
        hsc (r₂ + τ) r y, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hτ0) r), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hB r _).trans (hBM r hrk)) (by positivity)
    have hvan : ∀ y ∉ Icc (r₁ + τ) (r₁ + 2 * τ) ∪ Icc (r₂ + τ) (r₂ + 2 * τ), deriv^[r] χ y = 0 := by
      intro y hy; have hc : ∃ c, χ =ᶠ[nhds y] fun _ => c := by
        by_cases h1 : y < r₁ + τ
        · exact ⟨0, mem_of_superset (Iio_mem_nhds h1) fun u hu => by
            have : u < r₁ + τ := hu; dsimp [χ, χ₁]
            rw [hθ0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ0.le), zero_mul]⟩
        by_cases h3 : y < r₂ + τ
        · have h2 : r₁ + 2 * τ < y := not_le.mp fun h => hy (Or.inl ⟨not_lt.mp h1, h⟩)
          exact ⟨1, mem_of_superset (Ioo_mem_nhds h2 h3) fun u hu => by
            dsimp [χ, χ₁, χ₂]; rw [hθ1 _ ((one_le_div hτ0).mpr (by linarith [hu.1])),
              hθ0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hτ0.le), sub_zero,
                mul_one]⟩
        · have h4 : r₂ + 2 * τ < y := not_le.mp fun h => hy (Or.inr ⟨not_lt.mp h3, h⟩)
          exact ⟨0, mem_of_superset (Ioi_mem_nhds h4) fun u hu => by
            have : r₂ + 2 * τ < u := hu; dsimp [χ, χ₂]
            rw [hθ1 _ ((one_le_div hτ0).mpr (by linarith)), sub_self, mul_zero]⟩
      obtain ⟨c, hc⟩ := hc; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hr1
      have hz0 : ∀ i (u : ℝ), deriv^[i] (0 : ℝ → ℝ) u = 0 := fun i => by
        induction i with | zero => intro _; rfl | succ i ih => intro u; simp [iterate_succ_apply',
          funext ih]
      rw [hevi hc, iterate_succ_apply, show deriv (fun _ : ℝ =>
        c) = 0 from funext fun u => deriv_const u c, hz0]
    let F : ℝ → ℝ := fun y => |deriv^[r] χ y| ^ p * spikeFactor s y
    have hzo : ∀ n, (∀ y ∈ Ioo (ratSeq n + τ) (ratSeq n + 2 * τ), |deriv^[r] χ y| ≤ BM * τ⁻¹ ^ r) →
      IntegrableOn F (Ioo (ratSeq n + τ) (ratSeq n + 2 * τ)) ∧ ∫ y in Ioo (ratSeq n + τ) (ratSeq n +
      2 * τ), F y ≤ (BM + 1) ^ p * (2 : ℝ) ^ s * cf n * τ
            := by
      intro n hbd; let M0 : ℝ := (BM + 1) ^ p * (2 : ℝ) ^ s * cf n
      have hcf0 : 0 ≤ cf n := by dsimp [cf]; positivity
      have hpt : ∀ᵐ y ∂volume.restrict (Ioo (ratSeq n + τ) (ratSeq n + 2 * τ)), F y ≤ M0 := by
        filter_upwards [ae_restrict_of_ae (ae_spikeFactor_le hs0),
          ae_restrict_mem measurableSet_Ioo] with y hsf hy
        have hd1 : |deriv^[r] χ y| ^ p ≤ (BM + 1) ^ p * τ ^ (-((r : ℝ) * p)) := by
          have h1 := rpow_le_rpow (abs_nonneg _) ((hbd y hy).trans (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right zero_le_one) (by positivity))) hp0.le
          rwa [mul_rpow (by positivity) (by positivity), ← rpow_natCast τ⁻¹ r,
            inv_rpow hτ0.le, ← rpow_neg hτ0.le, ← rpow_mul hτ0.le, neg_mul] at h1
        have hd2 : spikeFactor s y ≤ cf n * (2 : ℝ) ^ s * τ ^ s := (hsf n).trans (by
          rw [mul_assoc, ← mul_rpow zero_le_two hτ0.le]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _)
            (by rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.2]) hs0.le) hcf0)
        have hτs : τ ^ (-((r : ℝ) * p)) * τ ^ s ≤ 1 := (rpow_add hτ0 _ _).symm ▸ rpow_le_one hτ0.le
          hτ1 (by dsimp [s]; nlinarith [(Nat.cast_le (α := ℝ)).mpr hrk])
        exact ((mul_le_mul hd1 hd2 (spikeFactor_pos s y).le (by positivity)).trans_eq
          (by dsimp [M0]; ring : _ = M0 * (τ ^ (-((r : ℝ) * p)) * τ ^ s))).trans
          (mul_le_of_le_one_right (by positivity) hτs)
      have hic : IntegrableOn (fun _ : ℝ => M0) (Ioo (ratSeq n + τ) (ratSeq n + 2 * τ)) :=
        integrableOn_const measure_Ioo_lt_top.ne
      have hi : IntegrableOn F (Ioo (ratSeq n + τ) (ratSeq n + 2 * τ)) := hic.mono'
        ((((continuous_rpow_const hp0.le).comp (hit_cd hχc r).continuous.norm).measurable.mul
        (measurable_spikeFactor s)).aestronglyMeasurable.restrict) (hpt.mono fun y hy =>
        by rwa [norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (spikeFactor_pos s y).le)])
      refine ⟨hi, (setIntegral_mono_ae_restrict hi hic hpt).trans_eq ?_⟩
      simp [M0, volume_real_Ioo, hτ0.le, show ratSeq n + 2 * τ - (ratSeq n +
        τ) = τ by ring, mul_comm]
    let S := Ioo (r₁ + τ) (r₁ + 2 * τ) ∪ Ioo (r₂ + τ) (r₂ + 2 * τ)
    have hae : F =ᵐ[volume] S.indicator F := Eventually.mono (compl_mem_ae_iff.mpr ((toFinite ({r₁ +
      τ, r₁ + 2 * τ, r₂ + τ, r₂ + 2 * τ} : Set ℝ)).measure_zero volume)) fun y hy => by
          by_cases hS : y ∈ S
          · exact (indicator_of_mem hS F).symm
          · simp only [indicator_of_notMem hS, F, hvan y fun hc => by
              simp only [S, mem_union, mem_Ioo, mem_Icc, mem_insert_iff, mem_singleton_iff]
                at hS hc hy
              rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hS (Or.inl ⟨lt_of_le_of_ne h1 fun e => hy (Or.inl e.symm), lt_of_le_of_ne h2
                  fun e => hy (Or.inr (Or.inl e))⟩)
              · exact hS (Or.inr ⟨lt_of_le_of_ne h1 fun e => hy (Or.inr (Or.inr (Or.inl e.symm))),
                  lt_of_le_of_ne h2 fun e => hy (Or.inr (Or.inr (Or.inr e)))⟩),
              abs_zero, zero_rpow hp0.ne', zero_mul]
    rw [integral_congr_ae hae, integral_indicator (measurableSet_Ioo.union measurableSet_Ioo),
      setIntegral_union (disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1, hsep])
        measurableSet_Ioo (hzo n₁ hbd₁).1 (hzo n₂ hbd₂).1]
    have hτe : τ ≤ ε / (2 * K) := (min_le_left _ _).trans (min_le_right _ _)
    calc _ ≤ (BM + 1) ^ p * (2 : ℝ) ^ s * cf n₁ * τ + (BM + 1) ^ p * (2 : ℝ) ^ s * cf n₂ * τ :=
          add_le_add (hzo n₁ hbd₁).2 (hzo n₂ hbd₂).2
      _ = K * τ := by dsimp [K]; ring
      _ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hτe hK0.le
      _ = ε / 2 := by field_simp [hK0.ne']
      _ < ε := half_lt_self hε
/-- Horizontal Hardy integration `(S_x f)(x, y) = ∫ t in 0..x, f(t, y)` on `ℝ²`. -/
noncomputable def planarHardy (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := hardyOp (fun t => f (t, z.2)) z.1
private lemma memLp_productWeight_iff {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) {p : ℝ}
    (hp : 1 ≤ p) {f : ℝ × ℝ → ℝ} (hfm : AEStronglyMeasurable f) : MemLp f (ofReal p) (weightMeasure
    (productWeight σ)) ↔ Integrable (fun z => |f z| ^ p * productWeight σ z) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hws : Measurable (productWeight σ) := (continuous_exp.measurable.comp
    (measurable_fst.pow_const 2).neg).mul (hσm.comp measurable_snd)
  have hw_nn : ∀ z, 0 ≤ productWeight σ z := fun z => mul_nonneg (exp_pos _).le (hσp z.2).le
  have hasm_w : AEStronglyMeasurable f (weightMeasure (productWeight σ)) := hfm.mono_ac
    (withDensity_absolutelyContinuous volume _)
  change eLpNorm f (ofReal p) (weightMeasure (productWeight σ)) < ⊤ ↔ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hp0).ne' ofReal_ne_top hasm_w,
    toReal_ofReal hp0.le, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0), weightMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ hws.ennreal_ofReal.aemeasurable
    (hfm.aemeasurable.enorm.pow_const p)]
  have hcgr : (fun z => ofReal (productWeight σ z) * ‖f z‖ₑ ^ p) =
      fun z => ‖|f z| ^ p * productWeight σ z‖ₑ := by
    ext z
    rw [enorm_eq_ofReal_abs (f z), ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← ofReal_mul (hw_nn
      z), mul_comm (productWeight σ z), enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg
      (abs_nonneg _) p) (hw_nn z))]
  have hl : ∫⁻ a, ((fun x => ofReal (productWeight σ x)) * fun x => ‖f x‖ₑ ^ p) a = ∫⁻ z, ‖|f z| ^ p
    * productWeight σ z‖ₑ := lintegral_congr_ae (ae_of_all _ fun z => congrFun hcgr z)
  rw [hl]
  exact ⟨fun h => ⟨((continuous_rpow_const hp0.le).comp_aestronglyMeasurable hfm.norm).mul
    hws.aestronglyMeasurable, h⟩, fun h => h.2⟩
/-- Pointwise-to-`L^p` planar Gaussian Hardy estimate on `ℝ²` with any positive measurable. -/
lemma planarHardy_bound {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) {p C : ℝ} (hp : 1 ≤ p)
    (hC : C ∈ hardyAdmissibleConstants 2 p) {f : ℝ × ℝ → ℝ} (hfm : AEStronglyMeasurable f) (hf :
    Integrable (fun z => |f z| ^ p * productWeight σ z)) : AEStronglyMeasurable (planarHardy f) ∧
    Integrable (fun z => |planarHardy f z| ^ p * productWeight σ z) ∧ ∫ z, |planarHardy f z| ^ p *
    productWeight σ z ≤ C ^ p * ∫ z, |f z| ^ p * productWeight σ z := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp; let g : ℝ × ℝ → ℝ := hfm.mk f
  have hgm : Measurable g := hfm.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[volume] g := hfm.ae_eq_mk
  have hfg_y : ∀ᵐ y : ℝ, (fun x => f (x, y)) =ᵐ[volume] (fun x => g (x, y)) := by
    exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν
      := (volume : Measure ℝ))).quasiMeasurePreserving.ae hfg)
  have hph_eq : ∀ᵐ y : ℝ, ∀ x : ℝ, planarHardy f (x, y) = planarHardy g (x, y) := hfg_y.mono fun y
    hy x => intervalIntegral.integral_congr_ae (hy.mono fun _ h _ => h)
  have hphg_meas : AEStronglyMeasurable (planarHardy g) := by
    have hps : StronglyMeasurable (fun z : ℝ × ℝ => ∫ t in Ioc 0 z.1, g (t, z.2)) := by
      have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) q.2 *
        (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (q.1.1 - q.2) * g (q.2, q.1.2)) :=
        (((measurable_const.indicator measurableSet_Ioi).comp measurable_snd).mul
        ((measurable_const.indicator measurableSet_Ici).comp (measurable_fst.fst.sub
        measurable_snd))).mul (hgm.comp (measurable_snd.prodMk measurable_fst.snd))
      have heq1 : (fun z : ℝ × ℝ => ∫ t in Ioc 0 z.1, g (t, z.2)) = fun z => ∫ t : ℝ, (Ioi (0 :
        ℝ)).indicator (fun _ => (1 : ℝ)) t *
            (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (z.1 - t) * g (t, z.2) := by
        ext z; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext t
        by_cases h1 : 0 < t <;> by_cases h2 : t ≤ z.1
        · simp [h1, h2, sub_nonneg.mpr h2]
        · simp [h1, h2, show ¬(0 ≤ z.1 - t) from fun h => h2 (sub_nonneg.mp h)]
        · simp [h1]
        · simp [h1]
      rw [heq1]; exact hm1.stronglyMeasurable.integral_prod_right'
    have hneg : StronglyMeasurable (fun z : ℝ × ℝ => ∫ t in Ioc z.1 0, g (t, z.2)) := by
      have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (q.2
        - q.1.1) * (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) q.2 * g (q.2, q.1.2)) :=
        (((measurable_const.indicator measurableSet_Ioi).comp (measurable_snd.sub
        measurable_fst.fst)).mul ((measurable_const.indicator measurableSet_Iic).comp
        measurable_snd)).mul (hgm.comp (measurable_snd.prodMk measurable_fst.snd))
      have heq2 : (fun z : ℝ × ℝ => ∫ t in Ioc z.1 0, g (t, z.2)) = fun z => ∫ t : ℝ, (Ioi (0 :
        ℝ)).indicator (fun _ => (1 : ℝ)) (t - z.1) *
            (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t * g (t, z.2) := by
        ext z; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext t
        by_cases h1 : z.1 < t <;> by_cases h2 : t ≤ 0
        · simp [h1, h2, sub_pos.mpr h1]
        · simp [h1, h2, sub_pos.mpr h1]
        · simp [h1, h2, show ¬(0 < t - z.1) from fun h => h1 (sub_pos.mp h)]
        · simp [h1, h2, show ¬(0 < t - z.1) from fun h => h1 (sub_pos.mp h)]
      rw [heq2]; exact hm2.stronglyMeasurable.integral_prod_right'
    have hmp : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.1} := measurableSet_Ici.preimage measurable_fst
    exact ((hps.indicator hmp).add (hneg.neg.indicator hmp.compl)).aestronglyMeasurable.congr
      (Eventually.of_forall fun z => by
        dsimp only [planarHardy, hardyOp, Pi.add_apply]
        by_cases hz : 0 ≤ z.1
        · rw [indicator_of_mem (s := {w : ℝ × ℝ | 0 ≤ w.1}) hz, indicator_of_notMem (s := {w : ℝ ×
            ℝ | 0 ≤ w.1}ᶜ) (fun h => h hz), add_zero, integral_of_le hz]
        · rw [indicator_of_notMem (s := {w : ℝ × ℝ | 0 ≤ w.1}) hz, indicator_of_mem (s := {w : ℝ ×
            ℝ | 0 ≤ w.1}ᶜ) hz, zero_add, Pi.neg_apply, integral_of_ge (not_le.mp hz).le])
  have hpm : AEStronglyMeasurable (planarHardy f) := by
    refine hphg_meas.congr ?_
    let E : Set ℝ := {y | ¬∀ x : ℝ, planarHardy f (x, y) = planarHardy g (x, y)}
    have hE0 : volume E = 0 := hph_eq
    obtain ⟨E', hE's, _, hE'0⟩ := exists_measurable_superset_of_null hE0
    have hp₀ : (volume : Measure (ℝ × ℝ)) (univ ×ˢ E') = 0 := by
      change (volume.prod volume) (univ ×ˢ E') = 0; rw [Measure.prod_prod, hE'0, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr hp₀] with z hz
    exact (not_not.mp (fun h => hz ⟨mem_univ z.1, hE's h⟩) z.1).symm
  have hgw : ∀ x : ℝ, expPowerWeight 2 x = rexp (-x ^ 2) := fun x => by
    simp [expPowerWeight, sq_abs]
  have hf_slice : ∀ᵐ y : ℝ, Integrable (fun x => |f (x, y)| ^ p * expPowerWeight 2 x) := by
    have hint_p : Integrable (fun z : ℝ × ℝ => |f z| ^ p * productWeight σ z) (volume.prod volume)
      := hf
    filter_upwards [hint_p.prod_left_ae] with y hy; have hpos_σ : σ y ≠ 0 := (hσp y).ne'
    refine (hy.div_const (σ y)).congr (Eventually.of_forall fun x => ?_)
    simp [productWeight, hgw, mul_div_assoc, div_self hpos_σ]
  have hslice_bd : ∀ᵐ y : ℝ, Integrable (fun x => |planarHardy f (x, y)| ^ p * rexp (-x ^ 2)) ∧ ∫
    x, |planarHardy f (x, y)| ^ p * rexp (-x ^ 2) ≤
          C ^ p * ∫ x, |f (x, y)| ^ p * rexp (-x ^ 2) := by
    filter_upwards [hf_slice, hfg_y] with y hy hgy
    have hfm_y : AEStronglyMeasurable (fun x => f (x, y)) := (hgm.comp (measurable_id.prodMk
      measurable_const)).aestronglyMeasurable.congr hgy.symm
    obtain ⟨hui, hub⟩ := hC.2 _ hfm_y hy
    refine ⟨hui.congr (Eventually.of_forall fun x => by
      dsimp only [planarHardy]; rw [hgw]), ?_⟩
    have hUnn : 0 ≤ ∫ x, |hardyOp (fun t => f (t, y)) x| ^ p * expPowerWeight 2 x := integral_nonneg
      fun x => mul_nonneg (rpow_nonneg (abs_nonneg _) p) (expPowerWeight_pos 2 x).le
    have hFnn : 0 ≤ ∫ x, |f (x, y)| ^ p * expPowerWeight 2 x := integral_nonneg fun x => mul_nonneg
      (rpow_nonneg (abs_nonneg _) p) (expPowerWeight_pos 2 x).le
    have hpow := rpow_le_rpow (rpow_nonneg hUnn _) hub hp0.le
    rw [one_div, rpow_inv_rpow hUnn hp0.ne', mul_rpow hC.1 (rpow_nonneg hFnn _),
      rpow_inv_rpow hFnn hp0.ne'] at hpow
    simpa only [planarHardy, hgw] using hpow
  have hlint : ∫⁻ z : ℝ × ℝ, ofReal (|planarHardy f z| ^ p * productWeight σ z) ≤
      ofReal (C ^ p * ∫ z, |f z| ^ p * productWeight σ z) := by
    have hprod_m : AEMeasurable (fun z : ℝ × ℝ => ofReal (|planarHardy f z| ^ p * productWeight σ
      z)) (volume.prod volume) := ((((continuous_rpow_const hp0.le).comp_aestronglyMeasurable
      hpm.norm).mul ((continuous_exp.measurable.comp (measurable_fst.pow_const 2).neg).mul (hσm.comp
      measurable_snd)).aestronglyMeasurable).aemeasurable.ennreal_ofReal)
    change ∫⁻ z, _ ∂(volume.prod volume) ≤ _; rw [lintegral_prod_symm _ hprod_m]
    have hle_y : ∫⁻ y : ℝ, ∫⁻ x : ℝ, ofReal (|planarHardy f (x, y)| ^ p * productWeight σ (x, y)) ≤
      ∫⁻ y : ℝ, ofReal (C ^ p * σ y * ∫ x : ℝ, |f (x, y)| ^ p * rexp (-x ^ 2)) := by
      refine lintegral_mono_ae (hslice_bd.mono fun y ⟨hui, hub⟩ => ?_)
      have hfac : ∀ x : ℝ, ofReal (|planarHardy f (x, y)| ^ p * productWeight σ (x, y)) = ofReal (σ
        y) * ofReal (|planarHardy f (x, y)| ^ p * rexp (-x ^ 2)) := fun x => by
        rw [← ofReal_mul (hσp y).le]; congr 1; dsimp [productWeight]; ring
      simp_rw [hfac]
      rw [lintegral_const_mul'' _ hui.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hui (ae_of_all _ fun _ => mul_nonneg (rpow_nonneg
        (abs_nonneg _) p) (exp_pos _).le), ← ofReal_mul (hσp y).le]
      refine ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left hub (hσp y).le
      linarith
    refine hle_y.trans (le_of_eq ?_)
    have hrhs_int : Integrable (fun y : ℝ =>
        C ^ p * σ y * ∫ x : ℝ, |f (x, y)| ^ p * rexp (-x ^ 2)) volume := by
      have hf₀ : Integrable (fun z : ℝ × ℝ => |f z| ^ p * productWeight σ z) (volume.prod volume) :=
        hf
      refine (hf₀.integral_prod_right.const_mul (C ^ p)).congr (Eventually.of_forall fun y => ?_)
      have : ∫ x : ℝ, |f (x, y)| ^ p * productWeight σ (x, y) =
          σ y * ∫ x : ℝ, |f (x, y)| ^ p * rexp (-x ^ 2) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by dsimp [productWeight]; ring)
      dsimp only; rw [this]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int (ae_of_all _ fun y => mul_nonneg (mul_nonneg
      (rpow_nonneg hC.1 p) (hσp y).le) (integral_nonneg fun _ => mul_nonneg (rpow_nonneg (abs_nonneg
      _) p) (exp_pos _).le))]
    congr 1
    have hf₀ : Integrable (fun z : ℝ × ℝ => |f z| ^ p * productWeight σ z) (volume.prod volume) :=
      hf
    calc ∫ y : ℝ, C ^ p * σ y * ∫ x : ℝ, |f (x, y)| ^ p * rexp (-x ^ 2)
        = C ^ p * ∫ y : ℝ, ∫ x : ℝ, |f (x, y)| ^ p * productWeight σ (x, y) := by
          rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun y => ?_)
          have : σ y * ∫ x : ℝ, |f (x, y)| ^ p * rexp (-x ^ 2) =
              ∫ x : ℝ, |f (x, y)| ^ p * productWeight σ (x, y) := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun x => by dsimp [productWeight]; ring)
          dsimp only; rw [mul_assoc, this]
      _ = C ^ p * ∫ z : ℝ × ℝ, |f z| ^ p * productWeight σ z := by
          rw [← integral_prod_symm _ hf₀]; rfl
  have hint_ph : Integrable (fun z => |planarHardy f z| ^ p * productWeight σ z) := by
    refine ⟨((continuous_rpow_const hp0.le).comp_aestronglyMeasurable hpm.norm).mul
      ((continuous_exp.measurable.comp (measurable_fst.pow_const 2).neg).mul (hσm.comp
      measurable_snd)).aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖|planarHardy f z| ^ p * productWeight σ z‖ₑ < ⊤
    have heq : ∫⁻ z, ‖|planarHardy f z| ^ p * productWeight σ z‖ₑ = ∫⁻ z, ofReal (|planarHardy f z|
      ^ p * productWeight σ z) :=
      lintegral_congr_ae (ae_of_all _ fun z => by
        dsimp only; rw [enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _)
          p) (show 0 ≤ productWeight σ z from mul_nonneg (exp_pos _).le (hσp z.2).le))])
    rw [heq]; exact lt_of_le_of_lt hlint ofReal_lt_top
  refine ⟨hpm, hint_ph, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ph (ae_of_all _ fun z => mul_nonneg (rpow_nonneg
    (abs_nonneg _) p) (mul_nonneg (exp_pos _).le (hσp z.2).le))] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rpow_nonneg hC.1 p) (integral_nonneg fun z : ℝ ×
    ℝ => mul_nonneg (rpow_nonneg (abs_nonneg _) p) (mul_nonneg (exp_pos _).le (hσp z.2).le)))).mp
    hlint
private noncomputable def planarHardyCLM {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) {p C
    : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] (hC : C ∈ hardyAdmissibleConstants 2 p) : Lp ℝ (ofReal
    p) (weightMeasure (productWeight σ)) →L[ℝ]
      Lp ℝ (ofReal p) (weightMeasure (productWeight σ)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hws : Measurable (productWeight σ) := (continuous_exp.measurable.comp
    (measurable_fst.pow_const 2).neg).mul (hσm.comp measurable_snd)
  have hwp : ∀ z : ℝ × ℝ, 0 < productWeight σ z := fun z => mul_pos (exp_pos _) (hσp z.2)
  have hmk : ∀ F : Lp ℝ (ofReal p) (weightMeasure (productWeight σ)),
      AEStronglyMeasurable (F : ℝ × ℝ → ℝ) := fun F => by
    have h1 := Lp.aestronglyMeasurable F; have hFg := h1.ae_eq_mk; unfold weightMeasure at hFg
    rw [EventuallyEq, ae_withDensity_iff hws.ennreal_ofReal] at hFg
    refine h1.stronglyMeasurable_mk.aestronglyMeasurable.congr ?_; filter_upwards [hFg] with z hz
    exact (hz (ofReal_pos.mpr (hwp z)).ne').symm
  have hmem_ph : ∀ F : Lp ℝ (ofReal p) (weightMeasure (productWeight σ)), MemLp (planarHardy F)
    (ofReal p) (weightMeasure (productWeight σ)) ∧ ‖(by
          have hf := (memLp_productWeight_iff hσm hσp hp (hmk F)).mp (Lp.memLp F)
          obtain ⟨hasm, hint, _⟩ := planarHardy_bound hσm hσp hp hC (hmk F) hf
          exact (memLp_productWeight_iff hσm hσp hp hasm).mpr hint :
          MemLp (planarHardy F) (ofReal p) (weightMeasure (productWeight σ))).toLp
          (planarHardy F)‖ ≤ C * ‖F‖ := fun F => by
    have hf := (memLp_productWeight_iff hσm hσp hp (hmk F)).mp (Lp.memLp F)
    obtain ⟨hasm, hint, hbd⟩ := planarHardy_bound hσm hσp hp hC (hmk F) hf
    have hm := (memLp_productWeight_iff hσm hσp hp hasm).mpr hint; refine ⟨hm, ?_⟩
    have hnorm_eq : ∀ (h : ℝ × ℝ → ℝ) (hhm : AEStronglyMeasurable h) (hhi : Integrable (fun z => |h
      z| ^ p * productWeight σ z)) (hhl : MemLp h (ofReal p) (weightMeasure (productWeight σ))),
        ‖hhl.toLp h‖ = (∫ z, |h z| ^ p * productWeight σ z) ^ (1 / p) := by
      intro h hhm hhi hhl
      rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr
        hp0).ne' ofReal_ne_top hhl.aestronglyMeasurable, toReal_ofReal hp0.le,
        one_div, ← toReal_rpow]
      congr 1; unfold weightMeasure
      rw [lintegral_withDensity_eq_lintegral_mul₀ hws.ennreal_ofReal.aemeasurable
        (hhm.aemeasurable.enorm.pow_const p), integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z
        => mul_nonneg (rpow_nonneg (abs_nonneg _) p) (hwp z).le) hhi.aestronglyMeasurable]
      congr 1; refine lintegral_congr_ae (ae_of_all _ fun z => ?_); simp only [Pi.mul_apply]
      rw [enorm_eq_ofReal_abs, ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← ofReal_mul (hwp z).le,
        mul_comm]
    have hF_norm : ‖F‖ = (∫ z, |(F : ℝ × ℝ → ℝ) z| ^ p * productWeight σ z) ^ (1 / p) := by
      have : F = (Lp.memLp F).toLp F := by rw [Lp.ext_iff]; exact (MemLp.coeFn_toLp _).symm
      conv_lhs => rw [this]
      exact hnorm_eq F (hmk F) hf (Lp.memLp F)
    rw [hnorm_eq _ hasm hint hm, hF_norm]
    have h1 := rpow_le_rpow (integral_nonneg fun z => mul_nonneg (rpow_nonneg (abs_nonneg _) p) (hwp
      z).le) hbd (one_div_nonneg.mpr hp0.le)
    rwa [mul_rpow (rpow_nonneg hC.1 p) (integral_nonneg fun z => mul_nonneg (rpow_nonneg (abs_nonneg
      _) p) (hwp z).le), one_div, rpow_rpow_inv hC.1 hp0.ne', ← one_div] at h1
  have hae_congr : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}, f₁ =ᵐ[weightMeasure (productWeight σ)] f₂ →
      planarHardy f₁ =ᵐ[weightMeasure (productWeight σ)] planarHardy f₂ := by
    intro f₁ f₂ h12; have hv : f₁ =ᵐ[volume] f₂ := by
      rw [EventuallyEq, weightMeasure, ae_withDensity_iff hws.ennreal_ofReal] at h12
      filter_upwards [h12] with z hz; exact hz (ofReal_pos.mpr (hwp z)).ne'
    have hy : ∀ᵐ y : ℝ, (fun x => f₁ (x, y)) =ᵐ[volume] (fun x => f₂ (x, y)) :=
      Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν :=
      (volume : Measure ℝ))).quasiMeasurePreserving.ae hv)
    let E : Set ℝ := {y | ¬∀ x : ℝ, planarHardy f₁ (x, y) = planarHardy f₂ (x, y)}
    have hE0 : volume E = 0 := hy.mono fun y h x => intervalIntegral.integral_congr_ae (h.mono fun _
      ht _ => ht)
    obtain ⟨E', hE's, _, hE'0⟩ := exists_measurable_superset_of_null hE0
    have hp₀ : (volume : Measure (ℝ × ℝ)) (univ ×ˢ E') = 0 := by
      change (volume.prod volume) (univ ×ˢ E') = 0; rw [Measure.prod_prod, hE'0, mul_zero]
    have hv_out : planarHardy f₁ =ᵐ[volume] planarHardy f₂ := by
      filter_upwards [compl_mem_ae_iff.mpr hp₀] with z hz
      exact not_not.mp (fun h => hz ⟨mem_univ z.1, hE's h⟩) z.1
    exact (withDensity_absolutelyContinuous volume _) hv_out
  exact LinearMap.mkContinuous
    { toFun := fun F => (hmem_ph F).1.toLp (planarHardy F)
      map_add' := fun F G => by
        rw [Lp.ext_iff]; have hf := (memLp_productWeight_iff hσm hσp hp (hmk F)).mp (Lp.memLp F)
        have hg := (memLp_productWeight_iff hσm hσp hp (hmk G)).mp (Lp.memLp G)
        have hloc : ∀ (H : ℝ × ℝ → ℝ) (hHm : AEStronglyMeasurable H), Integrable (fun z => |H z| ^ p
          * productWeight σ z) →
            ∀ᵐ y : ℝ, LocallyIntegrable (fun x => H (x, y)) := fun H hHm hHi => by
          have hgy : ∀ᵐ y : ℝ, (fun x => H (x, y)) =ᵐ[volume] (fun x => hHm.mk H (x, y)) :=
            Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν
            := (volume : Measure ℝ))).quasiMeasurePreserving.ae hHm.ae_eq_mk)
          filter_upwards [(show Integrable _ (volume.prod volume) from hHi).prod_left_ae, hgy] with
            y hy heq
          refine locallyIntegrable_of_expPowerWeight two_pos hp
            ((hHm.stronglyMeasurable_mk.measurable.comp (measurable_id.prodMk
            measurable_const)).aestronglyMeasurable.congr heq.symm) ?_
          exact (hy.div_const (σ y)).congr (ae_of_all _ fun x => by
            simp [productWeight, expPowerWeight, sq_abs, mul_div_assoc, div_self (hσp y).ne'])
        have hadd_y : ∀ᵐ y : ℝ, ∀ x : ℝ, planarHardy ((F : ℝ × ℝ → ℝ) + G) (x, y) =
              planarHardy F (x, y) + planarHardy G (x, y) := by
          filter_upwards [hloc F (hmk F) hf, hloc G (hmk G) hg] with y hFy hGy x
          exact intervalIntegral.integral_add (intervalIntegrable_iff.mpr
            ((hFy.integrableOn_isCompact isCompact_uIcc).mono_set Ioc_subset_Icc_self))
            (intervalIntegrable_iff.mpr ((hGy.integrableOn_isCompact isCompact_uIcc).mono_set
            Ioc_subset_Icc_self))
        let E : Set ℝ := {y | ¬∀ x : ℝ, planarHardy ((F : ℝ × ℝ → ℝ) + G) (x, y) = planarHardy F (x,
          y) + planarHardy G (x, y)}
        obtain ⟨E', hE's, _, hE'0⟩ := exists_measurable_superset_of_null (show volume E = 0 from
          hadd_y)
        have hp₀ : (volume : Measure (ℝ × ℝ)) (univ ×ˢ E') = 0 := by
          change (volume.prod volume) (univ ×ˢ E') = 0; rw [Measure.prod_prod, hE'0, mul_zero]
        have hae_v : planarHardy ((F : ℝ × ℝ → ℝ) + G) =ᵐ[weightMeasure (productWeight σ)]
          planarHardy F + planarHardy G := (withDensity_absolutelyContinuous volume _)
          (mem_of_superset (compl_mem_ae_iff.mpr hp₀) fun z hz => not_not.mp (fun h => hz ⟨mem_univ
          z.1, hE's h⟩) z.1)
        exact (MemLp.coeFn_toLp _).trans ((hae_congr (Lp.coeFn_add F G)).trans (hae_v.trans
          ((Lp.coeFn_add _ _).trans (((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)))).symm))
      map_smul' := fun c F => by
        rw [Lp.ext_iff]
        refine (MemLp.coeFn_toLp _).trans ((hae_congr (Lp.coeFn_smul c F)).trans ?_)
        have hsm : planarHardy (c • (F : ℝ × ℝ → ℝ)) = c • planarHardy F := by
          ext z; exact intervalIntegral.integral_const_mul c _
        exact (EventuallyEq.of_eq hsm).trans ((Lp.coeFn_smul c _).trans ((MemLp.coeFn_toLp
          _).const_smul c)).symm }
    C (fun F => (hmem_ph F).2)
private lemma planCoe {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) {p C : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ofReal p)] (hC : C ∈ hardyAdmissibleConstants 2 p) (F : Lp ℝ (ofReal p)
    (weightMeasure (productWeight σ))) : (planarHardyCLM hσm hσp hp hC F : ℝ × ℝ → ℝ)
    =ᵐ[weightMeasure (productWeight σ)] planarHardy F := by
  delta planarHardyCLM; dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _
/-- Smooth symmetric plateau bump `η ∈ C_c^∞(c - 2δ, c + 2δ)` with `0 ≤ η ≤ 1` and `η = 1`. -/
lemma exists_smooth_plateau_bump (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧
    (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧ (∀ t ∈ Icc (c - δ) (c + δ), η t = 1) ∧
      (∀ t ∉ Ioo (c - 2 * δ) (c + 2 * δ), η t = 0) := by
  obtain ⟨θ, hθc, hθ_le0, hθ_ge1, hθb, _⟩ := exists_smooth_step
  refine ⟨fun t => θ ((t - (c - 2 * δ)) / δ) * (1 - θ ((t - (c + δ)) / δ)), (hθc.comp
    ((contDiff_id.sub contDiff_const).div_const δ)).mul (contDiff_const.sub (hθc.comp
    ((contDiff_id.sub contDiff_const).div_const δ))), fun t => ⟨mul_nonneg (hθb _).1 (sub_nonneg.mpr
    (hθb _).2), mul_le_one₀ (hθb _).2 (sub_nonneg.mpr (hθb _).2) (sub_le_self 1 (hθb _).1)⟩, fun t
    ht => ?_, fun t ht => ?_⟩
  · change θ _ * (1 - θ _) = 1
    rw [hθ_ge1 _ ((one_le_div hδ).mpr (by linarith [ht.1])),
      hθ_le0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hδ.le), sub_zero, mul_one]
  · dsimp only
    by_cases h1 : t ≤ c - 2 * δ
    · rw [hθ_le0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]
    · have h2 : c + 2 * δ ≤ t := not_lt.mp fun hlt => ht ⟨not_le.mp h1, hlt⟩
      change θ _ * (1 - θ _) = 0
      have hge1 : 1 ≤ (t - (c + δ)) / δ := (one_le_div hδ).mpr (by linarith)
      rw [hθ_ge1 _ hge1, sub_self, mul_zero]
/-- Abstract `k`-th order Kufner-Opic vanishing-derivative cutoff property. -/
def HasVanishingDerivativeCutoffs (σ : ℝ → ℝ) (k : ℕ) (p : ℝ) : Prop := ∀ {a b η ε : ℝ}, 0 < η → 2 *
    η < b - a → 0 < ε → ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ y ∉ Ioo a b, χ y = 0) ∧ (∀ y, 0 ≤ χ
    y ∧ χ y ≤ 1) ∧ (∀ y ∈ Icc (a + η) (b - η), χ y = 1) ∧ (∀ r : ℕ, 1 ≤ r → r ≤ k → ∫ y, |deriv^[r]
    χ y| ^ p * σ y < ε)
lemma hasVanishingDerivativeCutoffs_spikeFactor {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) :
    HasVanishingDerivativeCutoffs (spikeFactor ((k : ℝ) * p)) k p :=
  fun hη0 hη hε => exists_spike_cutoff hk hp hη0 hη hε
private lemma contDiff_iterate_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ∀ j : ℕ, ContDiff ℝ
    (⊤ : ℕ∞) (deriv^[j] φ)
  | 0 => hφ
  | j + 1 => by
    rw [iterate_succ_apply']
    exact contDiff_infty.mpr fun m => (contDiff_succ_iff_deriv.mp ((contDiff_iterate_deriv hφ
      j).of_le (show ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top))).2.2
private lemma absRp {p : ℝ} (hp : 0 < p) (x y : ℝ) :
    |x + y| ^ p ≤ (2 : ℝ) ^ p * (|x| ^ p + |y| ^ p) := by
  have h1 : |x + y| ≤ 2 * max |x| |y| := (abs_add_le x y).trans
    (by linarith [le_max_left |x| |y|, le_max_right |x| |y|])
  have h2 := (rpow_le_rpow (abs_nonneg _) h1 hp.le).trans_eq (mul_rpow zero_le_two (le_trans
    (abs_nonneg x) (le_max_left _ _)))
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total |x| |y| with hxy | hxy
  · rw [max_eq_right hxy]; linarith [rpow_nonneg (abs_nonneg x) p]
  · rw [max_eq_left hxy]; linarith [rpow_nonneg (abs_nonneg y) p]
private lemma absSumRpoLe {ι : Type*} (s : Finset ι) (a : ι → ℝ) {p : ℝ} (hp : 0 < p) :
    |∑ i ∈ s, a i| ^ p ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, |a i| ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [zero_rpow hp.ne']
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => |a i|) hne
  have h1 : |∑ i ∈ s, a i| ≤ (s.card : ℝ) * |a i₀| := (abs_sum_le_sum_abs a s).trans
    ((sum_le_card_nsmul s (fun i => |a i|) |a i₀| fun i hi => hmax i hi).trans_eq (nsmul_eq_mul _
    _))
  refine ((rpow_le_rpow (abs_nonneg _) h1 hp.le).trans_eq (mul_rpow (Nat.cast_nonneg _) (abs_nonneg
    _))).trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (Nat.cast_nonneg _) p))
  exact single_le_sum (f := fun i => |a i| ^ p) (fun i _ => rpow_nonneg (abs_nonneg _) p) hi₀
private lemma isFP0 {ω : ℝ × ℝ → ℝ} (hωi : Integrable ω) : IsFiniteMeasure (weightMeasure ω) := ⟨by
    unfold weightMeasure; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun z => by
      rw [enorm_eq_ofReal_abs]; exact ofReal_le_ofReal (le_abs_self _)) hωi.2⟩
private lemma itlPs {f : ℝ → ℝ} (hfs : ∀ x, 0 < f x) (hfnt : Integrable f) : 0 < ∫ x, f x :=
    (integral_pos_iff_support_of_nonneg (fun x => (hfs x).le) hfnt).mpr
    (by rw [show support f = univ from eq_univ_of_forall fun x => (hfs x).ne']; simp)
private lemma integral_pos_of_pos₂ {f : ℝ × ℝ → ℝ} (hfs : ∀ z, 0 < f z) (hfnt : Integrable f) : 0 <
    ∫ z, f z :=
  (integral_pos_iff_support_of_nonneg (fun z => (hfs z).le) hfnt).mpr
    (by rw [show support f = univ from eq_univ_of_forall fun z => (hfs z).ne',
          Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod]; simp)
private lemma nrmLp {ω : ℝ × ℝ → ℝ} (hωm : Measurable ω) (hω0 : ∀ z, 0 ≤ ω z) {p : ℝ} (hp : 0 < p)
    {h : ℝ × ℝ → ℝ} (hh : MemLp h (ofReal p) (weightMeasure ω)) :
    ‖hh.toLp h‖ ^ p = ∫ z, |h z| ^ p * ω z := by
  have hp_ne : ofReal p ≠ 0 := (ofReal_pos.mpr hp).ne'
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne ofReal_ne_top
    hh.aestronglyMeasurable, toReal_ofReal hp.le,
    one_div, toReal_rpow, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have hint := hh.integrable_norm_rpow hp_ne ofReal_ne_top
  simp only [toReal_ofReal hp.le, norm_eq_abs] at hint; have h1 : ∫ z, |h z| ^ p ∂weightMeasure ω =
      (∫⁻ z, ‖h z‖ₑ ^ p ∂weightMeasure ω).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => rpow_nonneg (abs_nonneg _)
      p) hint.aestronglyMeasurable]
    congr 1; refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only; rw [enorm_eq_ofReal_abs, ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [← h1]; unfold weightMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hωm.ennreal_ofReal (ae_of_all _ fun _ =>
    ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only; rw [toReal_ofReal (hω0 z), smul_eq_mul, mul_comm]
private lemma mlpMb {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} {f g : α → ℝ} (hg :
    MemLp g p μ) (hf : AEStronglyMeasurable f μ) {M : ℝ} (hM : ∀ z, |f z| ≤ M) : MemLp (fun z => f z
    * g z) p μ :=
  (eLpNorm_mono_ae (hf.mul hg.aestronglyMeasurable) (ae_of_all _ fun z => by
    simp only [Pi.mul_apply, norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hM z).trans (le_abs_self M)) (abs_nonneg _))).trans_lt
    (hg.const_mul M)
private lemma mlpBw {ω : ℝ × ℝ → ℝ} (_hω_meas : Measurable ω) (hω0 : ∀ z, 0 ≤ ω z) (hωi : Integrable
    ω) {p : ℝ} (hp : 0 < p) {h : ℝ × ℝ → ℝ} (hh_asm : AEStronglyMeasurable h (weightMeasure ω)) {M :
    ℝ} (_hM : 0 ≤ M) (hbd : ∀ z, |h z| ≤ M) : MemLp h (ofReal p) (weightMeasure ω) ∧
      ∫ z, |h z| ^ p * ω z ≤ M ^ p * ∫ z, ω z := by
  have hfm_inst : IsFiniteMeasure (weightMeasure ω) := isFP0 hωi
  have hmem : MemLp h (ofReal p) (weightMeasure ω) :=
    have : ∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ], AEStronglyMeasurable h μ → MemLp h (ofReal
      p) μ := fun μ _ ha => MemLp.of_bound ha M (ae_of_all _ fun z => (norm_eq_abs (h z)).trans_le
      (hbd z))
    @this (weightMeasure ω) hfm_inst hh_asm
  refine ⟨hmem, ?_⟩; rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (rpow_nonneg (abs_nonneg _) p) (hω0
    z)) (hωi.const_mul _) (ae_of_all _ fun z => mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg
    _) (hbd z) hp.le) (hω0 z))
private lemma cont1 {d : ℕ} {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ d v) :
    ∀ {a b : ℕ}, a + b ≤ d → ContDiff ℝ ((d - (a + b) : ℕ)) (mixedPartial (a, b) v) := by
  have hx : ∀ a ≤ d, ContDiff ℝ ((d - a : ℕ)) (partialX^[a] v) := by
    intro a; induction a with
    | zero => intro _; simpa using hv
    | succ a ih =>
      intro ha; rw [iterate_succ_apply']
      exact contDiff_partialX (by convert ih (Nat.le_of_succ_le ha) using 2; omega)
  have hy : ∀ {m : ℕ} {w : ℝ × ℝ → ℝ}, ContDiff ℝ m w → ∀ b ≤ m,
      ContDiff ℝ ((m - b : ℕ)) (partialY^[b] w) := by
    intro m w hw b; induction b with
    | zero => intro _; simpa using hw
    | succ b ih =>
      intro hb; rw [iterate_succ_apply']
      exact contDiff_partialY (by convert ih (Nat.le_of_succ_le hb) using 2; omega)
  intro a b hab; exact (hy (hx a (by omega)) b (by omega)).of_le (Nat.cast_le.mpr (by omega))
private lemma mixP2 {d : ℕ} {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ d v) {a
    b : ℕ} (hab : a + b ≤ d) (z : ℝ × ℝ) : mixedPartial (a, b) (fun w => u w * v w) z = ∑ i ∈ range
    (a + 1), ∑ j ∈ range (b + 1), (a.choose i : ℝ) * (b.choose j : ℝ) *
          mixedPartial (i, j) u z * mixedPartial (a - i, b - j) v z := by
  have hp₁ : ∀ {w : ℝ × ℝ → ℝ} (r : ℕ) (q : ℝ × ℝ),
      partialX^[r] w q = deriv^[r] (fun x => w (x, q.2)) q.1 := by
    intro w r; induction r generalizing w with
    | zero => intro _; rfl
    | succ r ih => intro q; rw [iterate_succ_apply, iterate_succ_apply, ih]; rfl
  have hp₂ : ∀ {w : ℝ × ℝ → ℝ} (r : ℕ) (q : ℝ × ℝ),
      partialY^[r] w q = deriv^[r] (fun y => w (q.1, y)) q.2 := by
    intro w r; induction r generalizing w with
    | zero => intro _; rfl
    | succ r ih => intro q; rw [iterate_succ_apply, iterate_succ_apply, ih]; rfl
  have hxe : partialX^[a] (fun w => u w * v w) = fun q =>
      ∑ i ∈ range (a + 1), (a.choose i : ℝ) * partialX^[i] u q * partialX^[a - i] v q := by
    ext q; rw [hp₁]
    have h := congrFun (iterate_deriv_mul (f := fun x => u (x, q.2)) (g := fun x => v (x, q.2)) a
      ((hu.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top))
      ((hv.comp (contDiff_id.prodMk contDiff_const)).of_le (Nat.cast_le.mpr (by omega)))) q.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
    change deriv^[a] ((fun x => u (x, q.2)) * fun x => v (x, q.2)) q.1 = _
    rw [h, ← Finset.sum_range_reflect]; simp only [Nat.add_sub_cancel]
    refine sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp hi), Nat.choose_symm (Nat.lt_succ_iff.mp hi), ← hp₁,
      ← hp₁]; ring
  have hsum_y : ∀ (s : Finset ℕ) (F : ℕ → ℝ × ℝ → ℝ) (r : ℕ), (∀ i ∈ s, ContDiff ℝ r (F i)) →
      partialY^[r] (fun q => ∑ i ∈ s, F i q) = fun q => ∑ i ∈ s, partialY^[r] (F i) q := by
    intro s F r; induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hF; rw [iterate_succ_apply', ih fun i hi => (hF i hi).of_le (Nat.cast_le.mpr
        (Nat.le_succ r))]
      ext q; simp only [partialY]
      exact (HasDerivAt.fun_sum (u := s) (A := fun i y => partialY^[r] (F i) (q.1, y)) fun i hi =>
        by
        have hcd1 : ContDiff ℝ 1 (fun y => partialY^[r] (F i) (q.1, y)) := ((cont1 (hF i hi) (a :=
          0) (b := r) (by omega)).of_le
            (Nat.cast_le.mpr (by omega))).comp (contDiff_const.prodMk contDiff_id)
        rw [iterate_succ_apply']; exact (hcd1.differentiable one_ne_zero q.2).hasDerivAt).deriv
  have hsy := hsum_y (range (a + 1))
    (fun i q => (a.choose i : ℝ) * partialX^[i] u q * partialX^[a - i] v q) b fun i hi => by
      rw [Finset.mem_range] at hi
      exact (contDiff_const.mul ((contDiff_mixedPartial_infty i 0 hu).of_le (WithTop.coe_le_coe.mpr
        le_top))).mul ((cont1 hv (a := a - i) (b := 0) (by omega)).of_le
          (Nat.cast_le.mpr (by omega)))
  change partialY^[b] (partialX^[a] (fun w => u w * v w)) z = _; rw [hxe, congrFun hsy z]
  refine sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; rw [hp₂]
  have hmul : (fun y => (a.choose i : ℝ) * partialX^[i] u (z.1, y) * partialX^[a - i] v (z.1, y)) =
    fun y => ((a.choose i : ℝ) * partialX^[i] u (z.1, y)) * partialX^[a - i] v (z.1, y) := rfl
  have hu_i : ContDiff ℝ b (fun y => (a.choose i : ℝ) * partialX^[i] u (z.1, y)) :=
    contDiff_const.mul (((contDiff_mixedPartial_infty i 0 hu).comp (contDiff_const.prodMk
    contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top))
  have hv_i : ContDiff ℝ b (fun y => partialX^[a - i] v (z.1, y)) := ((cont1 hv (a := a - i) (b :=
    0) (by omega)).comp
      (contDiff_const.prodMk contDiff_id)).of_le (Nat.cast_le.mpr (by omega))
  rw [show (fun y => ((a.choose i : ℝ) * partialX^[i] u (z.1, y)) * partialX^[a - i] v (z.1,
    y)) = (fun y => (a.choose i : ℝ) * partialX^[i] u (z.1, y)) * (fun y => partialX^[a - i] v (z.1,
    y)) from rfl, congrFun (iterate_deriv_mul b hu_i hv_i) z.2]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [← Finset.sum_range_reflect]; simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp hj), Nat.choose_symm (Nat.lt_succ_iff.mp hj)]
  have hcm : deriv^[j] (fun y => (a.choose i : ℝ) * partialX^[i] u (z.1, y)) z.2 =
      (a.choose i : ℝ) * partialY^[j] (partialX^[i] u) z := by
    have h1 : ∀ r : ℕ, deriv^[r] (fun y => (a.choose i : ℝ) * partialX^[i] u (z.1, y)) =
        fun y => (a.choose i : ℝ) * deriv^[r] (fun t => partialX^[i] u (z.1, t)) y := by
      intro r; induction r with
      | zero => rfl
      | succ r ihr =>
        rw [iterate_succ_apply', ihr, iterate_succ_apply']; ext y
        exact (((contDiff_iterate_deriv ((contDiff_mixedPartial_infty i 0 hu).comp
          (contDiff_const.prodMk contDiff_id)) r).differentiable (by simp) y).hasDerivAt.const_mul
          _).deriv
    rw [h1 j]; dsimp only; rw [← hp₂]
  rw [hcm, ← hp₂]; unfold mixedPartial; ring
private lemma contOfParFam (D : ℕ × ℕ → ℝ × ℝ → ℝ) (hcnt : ∀ a b, Continuous (D (a, b))) (hdx : ∀ a
    b z, HasDerivAt (fun x => D (a, b) (x, z.2)) (D (a + 1, b) z) z.1) (hdy : ∀ a b z, HasDerivAt
    (fun y => D (a, b) (z.1, y)) (D (a, b + 1) z) z.2) :
    ContDiff ℝ (⊤ : ℕ∞) (D (0, 0)) := by
  have hmvt : ∀ (g g' : ℝ → ℝ) (x t A M : ℝ), 0 ≤ M → (∀ s, HasDerivAt g (g' s) s) →
      (∀ s, |s - x| ≤ |t| → |g' s - A| ≤ M) → |g (x + t) - g x - A * t| ≤ M * |t| := by
    intro g g' x t A M hM hg hb; rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have hlt : min x (x + t) < max x (x + t) := min_lt_max.mpr fun h => ht (by linarith)
      obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope g g' hlt (fun s _ => (hg
        s).continuousAt.continuousWithinAt) (fun s _ => hg s)
      have heq : g (x + t) - g x = g' ξ * t := by
        have h1 := ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hd).symm
        rcases lt_or_gt_of_ne ht with h | h
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at h1; linarith
        · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at h1; linarith
      have hξd : |ξ - x| ≤ |t| := by
        have ⟨h1, h2⟩ := hξ; rw [abs_le]; rcases lt_or_gt_of_ne ht with h | h
        · rw [min_eq_right (by linarith)] at h1; rw [max_eq_left (by linarith)] at h2
          rw [abs_of_neg h]; exact ⟨by linarith, by linarith⟩
        · rw [min_eq_left (by linarith)] at h1; rw [max_eq_right (by linarith)] at h2
          rw [abs_of_pos h]; exact ⟨by linarith, by linarith⟩
      rw [show g (x + t) - g x - A * t = (g' ξ - A) * t by linarith, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb ξ hξd) (abs_nonneg t)
  have hfd : ∀ a b z₀, HasFDerivAt (D (a, b)) (D (a + 1, b) z₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        D (a, b + 1) z₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) z₀ := fun a b z₀ => by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨δ₁, hδ₁, hb₁⟩ := continuousAt_iff.mp (hcnt (a + 1) b).continuousAt (c / 2) (half_pos hc)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := continuousAt_iff.mp (hcnt a (b + 1)).continuousAt (c / 2) (half_pos hc)
    refine eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh => ?_⟩
    rw [dist_zero_right] at hh
    have hh1 : |h.1| ≤ ‖h‖ := (norm_eq_abs h.1).symm.trans_le (norm_fst_le h)
    have hh2 : |h.2| ≤ ‖h‖ := (norm_eq_abs h.2).symm.trans_le (norm_snd_le h)
    have hx := hmvt (fun x => D (a, b) (x, z₀.2 + h.2)) (fun x => D (a + 1, b) (x, z₀.2 + h.2)) z₀.1
      h.1 (D (a + 1, b) z₀) (c / 2) (half_pos hc).le (fun x => hdx a b (x, z₀.2 + h.2))
      fun s hs => dist_eq _ _ ▸ (hb₁ (by
        rw [Prod.dist_eq, dist_eq, dist_eq, add_sub_cancel_left]
        exact max_lt ((hs.trans hh1).trans_lt (hh.trans_le (min_le_left _ _))) (hh2.trans_lt
          (hh.trans_le (min_le_left _ _))))).le
    have hy := hmvt (fun y => D (a, b) (z₀.1, y)) (fun y => D (a, b + 1) (z₀.1, y)) z₀.2 h.2 (D (a,
      b + 1) z₀) (c / 2) (half_pos hc).le (fun y => hdy a b (z₀.1, y))
      fun s hs => dist_eq _ _ ▸ (hb₂ (by
        rw [Prod.dist_eq, dist_self, dist_eq]
        exact max_lt hδ₂ ((hs.trans hh2).trans_lt (hh.trans_le (min_le_right _ _))))).le
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, norm_eq_abs]
    refine (show D (a, b) (z₀ + h) - D (a, b) z₀ - (D (a + 1, b) z₀ * h.1 + D (a, b + 1) z₀ * h.2) =
      (D (a, b) (z₀.1 + h.1, z₀.2 + h.2) - D (a, b) (z₀.1, z₀.2 + h.2) - D (a + 1, b) z₀ * h.1) +
      (D (a, b) (z₀.1, z₀.2 + h.2) - D (a, b) z₀ - D (a, b + 1) z₀ * h.2) by
      change D (a, b) (z₀.1 + h.1, z₀.2 + h.2) - _ - _ = _; ring) ▸
      ((abs_add_le _ _).trans (by nlinarith))
  have hall : ∀ m : ℕ, ∀ a b, ContDiff ℝ m (D (a, b)) := fun m => by
    induction m with
    | zero => exact fun a b => contDiff_zero.mpr (hcnt a b)
    | succ m ih =>
      exact fun a b => (contDiff_succ_iff_fderiv (n := (m : ℕ∞))).mpr
        ⟨fun z => (hfd a b z).differentiableAt, by simp, (funext fun z => (hfd a b z).fderiv) ▸
          ((ih (a + 1) b).smul contDiff_const).add ((ih a (b + 1)).smul contDiff_const)⟩
  exact contDiff_infty.mpr fun m => hall m 0 0
private lemma hasDPlaY {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : ℝ × ℝ) :
    HasDerivAt (fun y => planarHardy g (z.1, y)) (planarHardy (partialY g) z) z.2 := by
  have hg1 : ContDiff ℝ (⊤ : ℕ∞) (partialY g) := contDiff_mixedPartial_infty 0 1 hg
  let s0 : Set ℝ := uIoc 0 z.1; let A : ℝ := max |z.1| 1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc (-A) A
    ×ˢ Icc (z.2 - 1) (z.2 + 1)) hg1.continuous.continuousOn
  have hdom : HasDerivAt (fun y => ∫ t in s0, g (t, y)) (∫ t in s0, partialY g (t, z.2)) z.2 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s0)
    (Metric.ball_mem_nhds z.2 zero_lt_one) (Eventually.of_forall fun _ => (hg.continuous.comp
    (continuous_id.prodMk continuous_const)).aestronglyMeasurable) (((hg.continuous.comp
    (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
    isCompact_uIcc).mono_set Ioc_subset_Icc_self) (hg1.continuous.comp (continuous_id.prodMk
    continuous_const)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht y hy => by
        rw [mem_ball, dist_eq] at hy
        have htA : |t| ≤ A := (by
          rcases mem_uIoc.mp ht with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · exact abs_le.mpr ⟨by linarith [abs_nonneg z.1], by linarith [le_abs_self z.1]⟩
          · exact abs_le.mpr ⟨by linarith [neg_abs_le z.1], by linarith [abs_nonneg z.1]⟩ :
          |t| ≤ |z.1|).trans (le_max_left _ _)
        exact (hM (t, y) ⟨abs_le.mp htA, ⟨by linarith [(abs_lt.mp hy).1],
          by linarith [(abs_lt.mp hy).2]⟩⟩).trans (le_max_left M 0))
      (integrableOn_const (C := max M 0) measure_Ioc_lt_top.ne)
      (ae_of_all _ fun t y _ => ((hg.comp ((contDiff_const (c := t)).prodMk
        contDiff_id)).differentiable (by simp) y).hasDerivAt)).2
  rcases le_total 0 z.1 with hx | hx
  · dsimp only [s0] at hdom; rw [uIoc_of_le hx] at hdom
    change HasDerivAt (fun y => ∫ t in 0..z.1, g (t, y)) (∫ t in 0..z.1, partialY g (t, z.2)) z.2
    rw [integral_of_le hx]
    exact hdom.congr_of_eventuallyEq (Eventually.of_forall fun y => integral_of_le hx)
  · dsimp only [s0] at hdom; rw [uIoc_of_ge hx] at hdom
    change HasDerivAt (fun y => ∫ t in 0..z.1, g (t, y)) (∫ t in 0..z.1, partialY g (t, z.2)) z.2
    rw [integral_of_ge hx]
    exact hdom.neg.congr_of_eventuallyEq (Eventually.of_forall fun y => integral_of_ge hx)
private lemma taylor_bound_of_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {M : ℝ} (hM : 0 ≤ M) : ∀
    (d : ℕ), (∀ t : ℝ, |deriv^[d + 1] φ t| ≤ M) → ∀ {y₀ y : ℝ}, y₀ ≤ y → |φ y - ∑ l ∈ range (d + 1),
    deriv^[l] φ y₀ * ((y - y₀) ^ l / (l.factorial : ℝ))| ≤ M * (y - y₀) ^ (d + 1) := by
  intro d; induction d generalizing φ with
  | zero =>
    intro hbd y₀ y hy
    simp only [Nat.reduceAdd, Finset.range_one, sum_singleton, iterate_zero, id, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, mul_one, pow_one, iterate_one]
      at hbd ⊢
    have hfc' := integral_eq_sub_of_hasDerivAt (fun t _ => (hφ.differentiable (by simp)
      t).hasDerivAt)
      ((contDiff_iterate_deriv hφ 1).continuous.intervalIntegrable y₀ y)
    rw [← hfc', integral_of_le hy]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on (contDiff_iterate_deriv hφ
      1).continuous.norm.integrableOn_Ioc (integrableOn_const (C := M) (hs := by simp))
      measurableSet_Ioc fun t _ =>
      norm_eq_abs _ ▸ hbd t).trans ?_)
    simp [volume_real_Ioc, sub_nonneg.mpr hy, mul_comm]
  | succ d ih =>
    intro hbd y₀ y hy
    have hstep : ∀ t, y₀ ≤ t → |deriv φ t - ∑ l ∈ range (d + 1), deriv^[l + 1] φ y₀ * ((t - y₀) ^ l
      / (l.factorial : ℝ))| ≤ M * (t - y₀) ^ (d + 1) := fun t ht => by
      simpa only [iterate_one, ← iterate_succ_apply deriv _ φ] using ih (contDiff_iterate_deriv hφ
        1) (fun s => by rw [iterate_one, ← iterate_succ_apply deriv (d + 1) φ]; exact hbd s) ht
    let R : ℝ → ℝ := fun t => φ t - ∑ l ∈ range (d + 2), deriv^[l] φ y₀ * ((t - y₀) ^ l /
      (l.factorial : ℝ))
    let R' : ℝ → ℝ := fun t => deriv φ t - ∑ l ∈ range (d + 1), deriv^[l + 1] φ y₀ * ((t - y₀) ^ l /
      (l.factorial : ℝ))
    have hRd : ∀ t : ℝ, HasDerivAt R (R' t) t := fun t => by
      have hrw : (fun s => ∑ l ∈ range (d + 2), deriv^[l] φ y₀ * ((s - y₀) ^ l / (l.factorial : ℝ)))
        = fun s => deriv^[0] φ y₀ + ∑ l ∈ range (d + 1),
            deriv^[l + 1] φ y₀ * ((s - y₀) ^ (l + 1) / ((l + 1).factorial : ℝ)) := by
        ext s; rw [sum_range_succ']; simp [add_comm]
      refine (hφ.differentiable (by simp) t).hasDerivAt.sub ?_; rw [hrw]
      have hsum_d : HasDerivAt (fun s => ∑ l ∈ range (d + 1), deriv^[l + 1] φ y₀ * ((s - y₀) ^ (l +
        1) / ((l + 1).factorial : ℝ))) (∑ l ∈ range (d + 1), deriv^[l + 1] φ y₀ * ((t - y₀) ^ l /
        (l.factorial : ℝ))) t :=
        HasDerivAt.fun_sum fun l _ => by
          have hp : HasDerivAt (fun s => (s - y₀) ^ (l + 1)) (((l + 1 : ℕ) : ℝ) * (t - y₀) ^ l) t :=
            (((hasDerivAt_id t).sub_const y₀).pow (l + 1)).congr_deriv (by simp)
          have hfac : ((l + 1).factorial : ℝ) = ((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hne : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          exact ((hp.div_const ((l + 1).factorial : ℝ)).const_mul (deriv^[l + 1] φ y₀)).congr_deriv
            (by rw [hfac]; field_simp)
      exact ((hasDerivAt_const t (deriv^[0] φ y₀)).add hsum_d).congr_deriv (zero_add _)
    have hR'c : Continuous R' := (contDiff_iterate_deriv hφ 1).continuous.sub (continuous_finsetSum
      _ fun l _ => continuous_const.mul (((continuous_id.sub continuous_const).pow l).div_const _))
    have hRy0 : R y₀ = 0 := by dsimp only [R]; rw [sum_range_succ']; simp
    have hfc' := integral_eq_sub_of_hasDerivAt (fun t _ => hRd t) (hR'c.intervalIntegrable y₀ y)
    rw [hRy0, sub_zero, integral_of_le hy] at hfc'; change |R y| ≤ _; rw [← hfc']
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hR'c.norm.integrableOn_Ioc
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow (d + 1))).integrableOn_Ioc)
      measurableSet_Ioc fun t ht => norm_eq_abs _ ▸ hstep t ht.1.le).trans ?_)
    have hftc2 : ∫ t in y₀..y, (t - y₀) ^ (d + 1) = (y - y₀) ^ (d + 2) / ((d + 2 : ℕ) : ℝ) := by
      rw [integral_eq_sub_of_hasDerivAt (f := fun t => (t - y₀) ^ (d + 2) / ((d + 2 : ℕ) : ℝ)) (f'
        := fun t => (t - y₀) ^ (d + 1))
        (fun t _ => by
          have h1 : HasDerivAt (fun s => (s - y₀) ^ (d + 2))
              (((d + 2 : ℕ) : ℝ) * (t - y₀) ^ (d + 1)) t := by
            exact (((hasDerivAt_id t).sub_const y₀).pow (d + 2)).congr_deriv (by simp)
          have hne : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          exact (h1.div_const ((d + 2 : ℕ) : ℝ)).congr_deriv (by field_simp [hne]))
        (((continuous_id.sub continuous_const).pow (d + 1)).intervalIntegrable y₀ y)]
      simp
    rw [← integral_of_le hy]; change ∫ t in y₀..y, M * (t - y₀) ^ (d + 1) ≤ _
    rw [intervalIntegral.integral_const_mul, hftc2]
    exact mul_le_mul_of_nonneg_left (div_le_self (pow_nonneg (sub_nonneg.mpr hy) _)
      (by norm_cast; omega)) hM
private lemma mixP3 {s : Set (ℝ × ℝ)} (hs : IsClosed s) {f : ℝ × ℝ → ℝ}
    (h0 : ∀ z ∉ s, f z = 0) (a b : ℕ) {z : ℝ × ℝ} (hz : z ∉ s) : mixedPartial (a, b) f z = 0 := by
  have hx : ∀ i, partialX^[i] f =ᶠ[nhds z] 0 := fun i => by
    induction i with
    | zero => exact eventually_of_mem (hs.isOpen_compl.mem_nhds hz) h0
    | succ i ih =>
      rw [iterate_succ_apply']; filter_upwards [ih.eventually_nhds] with w hw
      exact ((EventuallyEq.comp_tendsto hw (continuous_id.prodMk
        continuous_const).continuousAt).deriv_eq).trans (deriv_const w.1 0)
  have hy : ∀ j, partialY^[j] (partialX^[a] f) =ᶠ[nhds z] 0 := fun j => by
    induction j with
    | zero => exact hx a
    | succ j ih =>
      rw [iterate_succ_apply']; filter_upwards [ih.eventually_nhds] with w hw
      exact ((EventuallyEq.comp_tendsto hw (continuous_const.prodMk
        continuous_id).continuousAt).deriv_eq).trans (deriv_const w.2 0)
  exact (hy b).self_of_nhds
private lemma exists_smooth_mollification_2d {d : ℕ} {B₀ : ℝ} (_ : 1 ≤ B₀) {h : ℝ × ℝ → ℝ} (hhc :
    ContDiff ℝ d h) (hho : ∀ z ∉ Ioo (-B₀) B₀ ×ˢ Ioo (-B₀) B₀, h z = 0) {δ : ℝ} (hδ : 0 < δ) : ∃ f :
    ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z ∉ Ioo (-(B₀ + 2)) (B₀ + 2) ×ˢ Ioo (-(B₀ + 2)) (B₀ + 2),
    f z = 0) ∧
      (∀ (a b : ℕ), a + b ≤ d → ∀ z, |mixedPartial (a, b) f z - mixedPartial (a, b) h z| ≤ δ) := by
  have hcsm : ∀ a b, a + b ≤ d → HasCompactSupport (mixedPartial (a, b) h) := fun a b _ =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun z hz =>
      by_contra fun hc => hz (mixP3 (isClosed_Icc.prod isClosed_Icc) (fun w hw => hho w fun hm => hw
        ⟨Ioo_subset_Icc_self hm.1, Ioo_subset_Icc_self hm.2⟩) a b hc)
  have huc : ∀ α : MultiIndex d, ∃ r > 0, ∀ z w, dist z w < r →
      dist (mixedPartial (α.1.1, α.1.2) h z) (mixedPartial (α.1.1, α.1.2) h w) ≤ δ := fun α => by
    obtain ⟨r, hr, hru⟩ := Metric.uniformContinuous_iff.mp ((hcsm _ _
      α.2).uniformContinuous_of_continuous (cont1 hhc α.2).continuous) δ hδ
    exact ⟨r, hr, fun z w hzw => (hru hzw).le⟩
  choose rfn hr0 hrfn using huc
  have hne : (Finset.univ : Finset (MultiIndex d)).Nonempty := ⟨⟨(0, 0), Nat.zero_le d⟩,
    Finset.mem_univ _⟩
  let η : ℝ := min 1 (Finset.univ.inf' hne rfn)
  have hη0 : 0 < η := lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr fun α _ => hr0 α)
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨η / 2, η, half_pos hη0, half_lt_self hη0⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hφl : LocallyIntegrable (φ.normed volume) := (φ.contDiff_normed (n :=
    ⊤)).continuous.locallyIntegrable
  have hdir : ∀ {g : ℝ × ℝ → ℝ}, HasCompactSupport g → ContDiff ℝ 1 g → ∀ e : ℝ × ℝ, ∀ z, fderiv ℝ
    (convolution (φ.normed volume) g L volume) z e =
        convolution (φ.normed volume) (fun w => fderiv ℝ g w e) L volume z :=
    fun {g} hcg hg e z => by
      rw [(hcg.hasFDerivAt_convolution_right L hφl hg z).fderiv]; dsimp only [convolution]
      exact ContinuousLinearMap.integral_apply ((hcg.fderiv ℝ).convolutionExists_right (L.precompR
        (ℝ × ℝ)) hφl (hg.continuous_fderiv one_ne_zero) z) e
  have hmpe : ∀ a b, a + b ≤ d → mixedPartial (a, b) (convolution (φ.normed volume) h L volume) =
      convolution (φ.normed volume) (mixedPartial (a, b) h) L volume := by
    intro a; have hx : a ≤ d → partialX^[a] (convolution (φ.normed volume) h L volume) =
        convolution (φ.normed volume) (partialX^[a] h) L volume := by
      induction a with
      | zero => intro _; rfl
      | succ a ih =>
        intro ha; rw [iterate_succ_apply', ih (by omega), iterate_succ_apply']
        have h1 : ContDiff ℝ 1 (partialX^[a] h) := (cont1 hhc (a := a) (b := 0) (by omega)).of_le
          (Nat.cast_le.mpr (by omega))
        ext z; have h1' := hdir (hcsm a 0 (by omega)) h1 (1, 0) z
        rw [partialX_eq_fderiv ((φ.hasCompactSupport_normed.contDiff_convolution_left L
          (φ.contDiff_normed : ContDiff ℝ (⊤ : ℕ∞) _)
          h1.continuous.locallyIntegrable).differentiable (by simp)) z]
        exact h1'.trans (congrFun (congrArg (fun u => convolution (φ.normed volume) u L volume)
          (funext fun w => (partialX_eq_fderiv (h1.differentiable one_ne_zero) w).symm)) z)
    intro b; induction b with
    | zero => intro hab; exact hx (by omega)
    | succ b ih =>
      intro hab; unfold mixedPartial; rw [iterate_succ_apply']
      change partialY (mixedPartial (a, b) _) = _; rw [ih (by omega)]
      have h1 : ContDiff ℝ 1 (mixedPartial (a, b) h) := (cont1 hhc (a := a) (b := b)
        (by omega)).of_le (Nat.cast_le.mpr (by omega))
      ext z; rw [partialY_eq_fderiv ((φ.hasCompactSupport_normed.contDiff_convolution_left L
        (φ.contDiff_normed : ContDiff ℝ (⊤ : ℕ∞) _) h1.continuous.locallyIntegrable).differentiable
        (by simp)) z,
        hdir (hcsm a b (by omega)) h1 (0, 1) z]
      have heq : (fun w => fderiv ℝ (mixedPartial (a, b) h) w (0, 1)) = mixedPartial (a, b + 1) h :=
        funext fun w => (partialY_eq_fderiv (h1.differentiable one_ne_zero) w).symm.trans
        (by unfold mixedPartial; rw [iterate_succ_apply'])
      rw [heq]; rfl
  refine ⟨convolution (φ.normed volume) h L volume,
    φ.hasCompactSupport_normed.contDiff_convolution_left L φ.contDiff_normed
    hhc.continuous.locallyIntegrable, fun z hz => ?_, fun a b hab z => ?_⟩
  · have hsub : ∀ w ∈ Metric.ball z φ.rOut, h w = 0 := fun w hw => hho w fun hm => by
      have hlt : max |w.1 - z.1| |w.2 - z.2| < η := by
        simpa only [φ, Prod.dist_eq, dist_eq] using mem_ball.mp hw
      have hd : max |w.1 - z.1| |w.2 - z.2| < 1 := hlt.trans_le (min_le_left _ _)
      have h1 := abs_lt.mp ((le_max_left _ _).trans_lt hd)
      have h2 := abs_lt.mp ((le_max_right _ _).trans_lt hd)
      exact hz ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩,
        ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩⟩
    rw [φ.normed_convolution_eq_right fun w hw => (hsub w hw).trans (hsub z (mem_ball_self
      φ.rOut_pos)).symm, hsub z (mem_ball_self φ.rOut_pos)]
  · let α : MultiIndex d := ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), hab⟩; rw [hmpe a b hab, ← dist_eq]
    exact φ.dist_normed_convolution_le (cont1 hhc hab).continuous.aestronglyMeasurable fun w hw =>
      hrfn α w z ((mem_ball.mp hw).trans_le ((min_le_right _ _).trans (Finset.inf'_le rfn
      (Finset.mem_univ α))))
private lemma plaP6 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    let D : ℕ × ℕ → ℝ × ℝ → ℝ := fun ab => if ab.1 = 0 then planarHardy (mixedPartial (0, ab.2) f)
      else mixedPartial (ab.1 - 1, ab.2) f
    ContDiff ℝ (⊤ : ℕ∞) (D (0, 0)) ∧ ∀ a b, mixedPartial (a, b) (D (0, 0)) = D (a, b) := by
  intro D
  have hdy0 : ∀ b z, HasDerivAt (fun y => planarHardy (mixedPartial (0, b) f) (z.1, y)) (planarHardy
    (mixedPartial (0, b + 1) f) z) z.2 := fun b z =>
    (show partialY (mixedPartial (0, b) f) = mixedPartial (0, b + 1) f by
      unfold mixedPartial; rw [iterate_succ_apply']) ▸
      hasDPlaY (contDiff_mixedPartial_infty 0 b hf) z
  have hdx : ∀ a b z, HasDerivAt (fun x => D (a, b) (x, z.2)) (D (a + 1, b) z) z.1 := fun a b z =>
    by
    rcases a with _ | a
    · change HasDerivAt (fun x => ∫ t in 0..x, mixedPartial (0, b) f (t, z.2)) (mixedPartial (0, b)
        f z) z.1
      exact (((contDiff_mixedPartial_infty 0 b hf).continuous.comp (continuous_id.prodMk
        continuous_const)).integral_hasStrictDerivAt 0 z.1).hasDerivAt
    · have hcm : ∀ j (w : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) w →
          partialX (partialY^[j] w) = partialY^[j] (partialX w) := fun j => by
        induction j with
        | zero => intro _ _; rfl
        | succ j ih =>
          intro w hw; rw [iterate_succ_apply', iterate_succ_apply', ← ih w hw]
          exact (partialX_partialY_comm ((contDiff_mixedPartial_infty 0 j hw).of_le
            (WithTop.coe_le_coe.mpr le_top)))
      have heq : partialX (mixedPartial (a, b) f) z = mixedPartial (a + 1, b) f z := by
        change partialX (partialY^[b] (mixedPartial (a, 0) f)) z = partialY^[b] (partialX^[a + 1] f)
          z
        rw [congrFun (hcm b _ (contDiff_mixedPartial_infty a 0 hf)) z, iterate_succ_apply']; rfl
      simpa only [D, reduceCtorEq, if_false, Nat.add_sub_cancel] using heq ▸
        (((contDiff_mixedPartial_infty a b hf).comp (contDiff_id.prodMk (contDiff_const (c :=
        z.2)))).differentiable (by simp) z.1).hasDerivAt
  have hdy : ∀ a b z, HasDerivAt (fun y => D (a, b) (z.1, y)) (D (a, b + 1) z) z.2 := fun a b z =>
    by
    dsimp only [D]; split_ifs
    · exact hdy0 b z
    · exact (show partialY (mixedPartial (a - 1, b) f) z = mixedPartial (a - 1, b + 1) f z by
        unfold mixedPartial; rw [iterate_succ_apply']) ▸
        (((contDiff_mixedPartial_infty (a - 1) b hf).comp ((contDiff_const (c := z.1)).prodMk
          contDiff_id)).differentiable (by simp) z.2).hasDerivAt
  refine ⟨contOfParFam D (fun a b => by
    dsimp only [D]; split_ifs
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (z : ℝ ×
        ℝ) (t : ℝ) => mixedPartial (0, b) f (t, z.2)) ((contDiff_mixedPartial_infty 0 b
        hf).continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
        continuous_fst
    · exact (contDiff_mixedPartial_infty (a - 1) b hf).continuous) hdx hdy, ?_⟩
  have hx : ∀ a, partialX^[a] (D (0, 0)) = D (a, 0) := fun a => by
    induction a with
    | zero => rfl
    | succ a ih => rw [iterate_succ_apply', ih]; ext z; exact (hdx a 0 z).deriv
  intro a b; induction b with
  | zero => exact hx a
  | succ b ih =>
    unfold mixedPartial; rw [iterate_succ_apply']
    change partialY (mixedPartial (a, b) (D (0, 0))) = _; rw [ih]; ext z; exact (hdy a b z).deriv
private lemma exisScaCut : ∃ (β : ℝ → ℝ) (M : ℕ → ℝ), ContDiff ℝ (⊤ : ℕ∞) β ∧ (∀ t, 0 ≤ β t ∧ β t ≤
    1) ∧ (∀ t, |t| ≤ 1 → β t = 1) ∧ (∀ t ∉ Ioo (-2 : ℝ) 2, β t = 0) ∧ (∀ j, 1 ≤ M j) ∧ (∀ {R : ℝ}, 1
    ≤ R → ∀ j t, |deriv^[j] (fun s => β (s / R)) t| ≤ M j) ∧ (∀ {R : ℝ}, 0 < R → ∀ j t, |t| < R →
    deriv^[j] (fun s => β (s / R)) t = if j = 0 then 1 else
        0) := by
  obtain ⟨β, hcd, h01, h1, hout⟩ := exists_smooth_plateau_bump 0 (δ := 1) zero_lt_one
  simp only [zero_sub, zero_add, mul_one] at h1 hout
  have hbd : ∀ j, ∃ K ≥ (1 : ℝ), ∀ t, |deriv^[j] β t| ≤ K := fun j => by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-2 : ℝ) 2)
      (contDiff_iterate_deriv hcd j).continuous.continuousOn
    exact ⟨max K 1, le_max_right _ _, fun t => if ht : t ∈ Icc (-2 : ℝ) 2 then
      ((norm_eq_abs _).symm.trans_le (hK t ht)).trans (le_max_left _ _) else by
      rw [iter2 isClosed_Icc (fun s hs => hout s (Ioo_subset_Icc_self.mt hs)) j ht, abs_zero]; exact
        zero_le_one.trans (le_max_right _ _)⟩
  choose M hM1 hM using hbd
  refine ⟨β, M, hcd, h01, fun t ht => h1 t (abs_le.mp ht), hout, hM1, fun {R} hR j t => ?_, fun {R}
    hR j t ht => ?_⟩
  · have he : ∀ i, deriv^[i] (fun s => β (s / R)) = fun u => R⁻¹ ^ i * deriv^[i] β (u / R) := fun i
      => by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [iterate_succ_apply', ih, iterate_succ_apply']; ext u
        exact ((((contDiff_iterate_deriv hcd i).differentiable (by simp) (u / R)).hasDerivAt.comp u
          ((hasDerivAt_id u).div_const R)).const_mul (R⁻¹ ^ i)).deriv.trans (by ring)
    rw [he j, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) j)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (inv_nonneg.mpr (by linarith))
      (inv_le_one_of_one_le₀ hR))).trans (hM j _)
  · rcases j with _ | j
    · exact h1 _ (abs_le.mp (by rw [abs_div, abs_of_pos hR, div_le_one hR]; exact ht.le))
    · rw [if_neg j.succ_ne_zero]
      have hev : (fun s => β (s / R) - 1) =ᶠ[nhds t] 0 := eventually_of_mem (IsOpen.mem_nhds
        (isOpen_lt continuous_abs continuous_const) ht) fun s hs => sub_eq_zero.mpr (h1 _ (abs_le.mp
        (by rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hs.le)))
      have hd : ∀ i, deriv^[i + 1] (fun s => β (s / R)) =ᶠ[nhds t] 0 := fun i => by
        induction i with
        | zero =>
          have h1e : (fun s => β (s / R)) =ᶠ[nhds t] fun _ => (1 : ℝ) := hev.mono fun s hs =>
            sub_eq_zero.mp hs
          exact h1e.deriv.trans (EventuallyEq.of_eq (funext fun s => deriv_const s (1 : ℝ)))
        | succ i ih =>
          rw [show i + 1 + 1 = (i + 1).succ from rfl, iterate_succ_apply']
          exact ih.deriv.trans (EventuallyEq.of_eq (funext fun s => deriv_const s 0))
      exact (hd j).self_of_nhds
private lemma dense_compact_smooth_in_core {ω : ℝ × ℝ → ℝ} (hωm : Measurable ω) (hω0 : ∀ z, 0 ≤ ω z)
    (hωi : Integrable ω) (d : ℕ) {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] {g : ℝ × ℝ → ℝ} (hg :
    InSmoothSobolevCore ω d (ofReal p) g) {ε : ℝ} (hε : 0 < ε) : ∃ (f : ℝ × ℝ → ℝ) (B : ℝ) (hf :
    InSmoothSobolevCore ω d (ofReal p) f), 1 ≤ B ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z ∉ Ioo (-B) B ×ˢ Ioo
    (-B) B, f z = 0) ∧ ‖jetOfSmooth f hf - jetOfSmooth g hg‖ < ε := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨β, Mβ, hβc, _, hβ_1, hβo, hMβ1, hβs, hβi⟩ := exisScaCut
  let Φ : ℕ → ℝ × ℝ → ℝ := fun n z => β (z.1 / ((n : ℝ) + 1)) * β (z.2 / ((n : ℝ) + 1))
  let gN : ℕ → ℝ × ℝ → ℝ := fun n z => Φ n z * g z
  have hΦc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Φ n) := fun n => (hβc.comp (contDiff_fst.div_const _)).mul
    (hβc.comp (contDiff_snd.div_const _))
  have hΦ_bd : ∀ n i j z, |mixedPartial (i, j) (Φ n) z| ≤ Mβ i * Mβ j := fun n i j z => by
    have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [congrFun (mixedPartial_tensor i j (fun s => β (s / ((n : ℝ) + 1))) (fun s => β (s / ((n : ℝ)
      + 1)))) z, abs_mul]
    exact mul_le_mul (hβs hR i z.1) (hβs hR j z.2) (abs_nonneg _) (zero_le_one.trans (hMβ1 i))
  have hgi : ∀ α : MultiIndex d, Integrable (fun z => |mixedPartial (α.1.1, α.1.2) g z| ^ p * ω z)
    :=
    fun α => by
      have h := (hg.2 α).integrable_norm_rpow (ofReal_pos.mpr hp0).ne' ofReal_ne_top
      rw [toReal_ofReal hp0.le] at h; unfold weightMeasure at h
      rw [integrable_withDensity_iff hωm.ennreal_ofReal (ae_of_all _ fun _ => ofReal_lt_top)] at h
      exact h.congr (ae_of_all _ fun z => by
        dsimp; rw [toReal_ofReal (hω0 z), mul_comm])
  have hgNc : ∀ n, InSmoothSobolevCore ω d (ofReal p) (gN n) := fun n =>
    ⟨((hΦc n).of_le (WithTop.coe_le_coe.mpr le_top)).mul hg.1, fun α => by
      rw [show mixedPartial (α.1.1, α.1.2) (gN n) = _ from funext (mixP2 (hΦc n) hg.1 α.2)]
      refine memLp_finsetSum _ fun i hi => memLp_finsetSum _ fun j hj => ?_
      rw [Finset.mem_range] at hi hj
      exact mlpMb (hg.2 ⟨(⟨(α.1.1 : ℕ) - i, by omega⟩, ⟨(α.1.2 : ℕ) - j, by omega⟩),
          by have := α.2; dsimp; omega⟩)
        (continuous_const.mul (contDiff_mixedPartial_infty i j (hΦc
          n)).continuous).aestronglyMeasurable
        fun z => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hΦ_bd n i j z) (by positivity)⟩
  have hsub : ∀ {u v} (hu : InSmoothSobolevCore ω d (ofReal p) u) (hv : InSmoothSobolevCore ω d
    (ofReal p) v), ‖jetOfSmooth u hu - jetOfSmooth v hv‖ ^ p = ∑ α : MultiIndex d, ∫
    z, |mixedPartial (α.1.1, α.1.2) u z - mixedPartial (α.1.1, α.1.2) v z| ^ p * ω z :=
    fun {u v} hu hv => by
      have := norm_jetOfSmooth_rpow hωm hω0 d hp (inSmoothSobolevCore_add hu
        (inSmoothSobolevCore_smul (-1) hv))
      have he : jetOfSmooth u hu - jetOfSmooth v hv =
          jetOfSmooth _ (inSmoothSobolevCore_add hu (inSmoothSobolevCore_smul (-1) hv)) := by
        rw [sub_eq_add_neg, ← one_smul ℝ (jetOfSmooth v hv), ← neg_smul, ← jetOfSmooth_smul,
          ← jetOfSmooth_add]
      rw [he, this]; refine sum_congr rfl fun α _ => integral_congr_ae (ae_of_all _ fun z => ?_)
      change |mixedPartial (α.1.1, α.1.2) (u + (fun q => (-1 : ℝ) * v q)) z| ^ p * ω z = _
      rw [mixedPartial_add hu.1 (contDiff_const.mul hv.1) α.2, show (fun q => (-1 : ℝ) * v q) = (-1
        : ℝ) • v from rfl, mixedPartial_const_smul α.1.1 α.1.2 (-1 : ℝ) v]; simp [Pi.add_apply,
        sub_eq_add_neg]
  have ht : Tendsto (fun n => ‖jetOfSmooth (gN n) (hgNc n) - jetOfSmooth g hg‖ ^ p)
      atTop (nhds 0) := by
    simp_rw [fun n => hsub (hgNc n) hg]; rw [show (0 : ℝ) = ∑ _ : MultiIndex d, 0 by simp]
    refine tendsto_finsetSum _ fun α _ => ?_; let a := (α.1.1 : ℕ); let b := (α.1.2 : ℕ)
    let C : ℕ → ℕ → ℝ := fun i j => ((a.choose i : ℝ) * (b.choose j : ℝ) * (Mβ i * Mβ j)) ^ p
    rw [show (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (F := fun n z => |mixedPartial (α.1.1, α.1.2)
      (gN n) z - mixedPartial (α.1.1, α.1.2) g z| ^ p * ω z) (fun z => (2 : ℝ) ^ p * (((a + 1 : ℕ) :
      ℝ) ^ p * ∑ i ∈ range (a + 1), ((b + 1 : ℕ) : ℝ) ^ p * ∑ j ∈ range (b + 1), C i j *
      (|mixedPartial (a - i, b - j) g z| ^ p * ω z) + |mixedPartial (a, b) g z| ^ p * ω z)) (fun n
      => ((((continuous_mixedPartial (hgNc n).1 α.2).sub (continuous_mixedPartial hg.1
      α.2)).abs.rpow_const fun _ => Or.inr hp0.le).measurable.mul hωm).aestronglyMeasurable)
      (Integrable.const_mul ((Integrable.const_mul (integrable_finsetSum _ fun i hi =>
      Integrable.const_mul (integrable_finsetSum _ fun j hj => (hgi ⟨(⟨a - i, by omega⟩,
      ⟨b - j, by omega⟩), by have := α.2; dsimp; omega⟩).const_mul _) _) _).add
        (hgi α)) _)
      (fun n => ae_of_all _ fun z => by
        dsimp; rw [abs_of_nonneg (mul_nonneg (by positivity) (hω0 z))]
        have h1 := absRp hp0 (mixedPartial (a, b) (gN n) z) (-mixedPartial (a, b) g z)
        rw [← sub_eq_add_neg, abs_neg] at h1
        have h2 : |mixedPartial (a, b) (gN n) z| ^ p ≤ ((a + 1 : ℕ) : ℝ) ^ p * ∑ i ∈ range (a + 1),
          ((b + 1 : ℕ) : ℝ) ^ p * ∑ j ∈ range (b + 1),
              C i j * |mixedPartial (a - i, b - j) g z| ^ p := by
          rw [mixP2 (hΦc n) hg.1 α.2 z]
          refine (absSumRpoLe _ _ hp0).trans (by
            rw [card_range]; exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
              (absSumRpoLe _ _ hp0).trans (by
                rw [card_range]; exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => by
                  rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]
                  refine mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) ?_ hp0.le)
                    (by positivity)
                  rw [abs_mul, abs_of_nonneg (by positivity)]
                  exact mul_le_mul_of_nonneg_left (hΦ_bd n i j z) (by positivity)) (by positivity)))
                    (by positivity))
        refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2
          le_rfl) (by positivity))) (hω0 z)).trans_eq ?_
        simp only [mul_add, add_mul, sum_mul, mul_sum, mul_assoc])
      (ae_of_all _ fun z => by
        obtain ⟨N, hN⟩ := exists_nat_gt (max |z.1| |z.2|)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        have hR : max |z.1| |z.2| < (n : ℝ) + 1 := hN.trans_le
          (by linarith [(Nat.cast_le (α := ℝ)).mpr hn])
        have heq : mixedPartial (a, b) (gN n) z = mixedPartial (a, b) g z := by
          rw [mixP2 (hΦc n) hg.1 (a := a) (b := b) α.2 z, sum_eq_single 0
            (fun i _ hi => sum_eq_zero fun j _ => by
              rw [congrFun (mixedPartial_tensor i j (fun s => β (s / ((n : ℝ) + 1))) (fun s => β (s
                / ((n : ℝ) + 1)))) z, hβi (by positivity) i z.1 ((le_max_left _ _).trans_lt hR),
                if_neg hi]; ring)
            (fun h => (h (Finset.mem_range.mpr a.zero_lt_succ)).elim),
            sum_eq_single 0 (fun j _ hj => by
              rw [congrFun (mixedPartial_tensor 0 j (fun s => β (s / ((n : ℝ) + 1))) (fun s => β (s
                / ((n : ℝ) + 1)))) z, hβi (by positivity) j z.2 ((le_max_right _ _).trans_lt hR),
                if_neg hj]; ring)
            (fun h => (h (Finset.mem_range.mpr b.zero_lt_succ)).elim)]
          have h1 := hβi (by positivity : (0 : ℝ) < (n : ℝ) + 1) 0 z.1
            ((le_max_left _ _).trans_lt hR)
          have h2 := hβi (by positivity : (0 : ℝ) < (n : ℝ) + 1) 0 z.2
            ((le_max_right _ _).trans_lt hR)
          simp only [iterate_zero, id] at h1 h2; simp [mixedPartial, Φ, h1, h2]
        dsimp; rw [heq, sub_self, abs_zero, zero_rpow hp0.ne', zero_mul])
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (rpow_pos_of_pos (half_pos hε) p))).exists
  let B₀ : ℝ := 2 * ((N : ℝ) + 1); let K : ℝ := (Fintype.card (MultiIndex d) : ℝ) * (∫ z, ω z) + 1
  have hKp : 0 < K := by have : 0 ≤ ∫ z, ω z := integral_nonneg hω0; positivity
  let τ : ℝ := ε / 4 / K ^ (1 / p); have hτ : 0 < τ := div_pos (by linarith) (by positivity)
  obtain ⟨f, hf_cd, hfo, hf_ap⟩ := exists_smooth_mollification_2d (d := d) (B₀ := B₀)
    (by dsimp [B₀]; linarith [Nat.cast_nonneg (α := ℝ) N]) (hgNc N).1
    (fun z hz => by
      have hp' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      by_cases h1 : z.1 ∈ Ioo (-B₀) B₀
      · simp [gN, Φ, hβo (z.2 / ((N : ℝ) + 1)) fun hm => hz ⟨h1,
          by linarith [(lt_div_iff₀ hp').mp hm.1], by linarith [(div_lt_iff₀ hp').mp hm.2]⟩]
      · simp [gN, Φ, hβo (z.1 / ((N : ℝ) +
          1)) fun hm => h1
          ⟨by linarith [(lt_div_iff₀ hp').mp hm.1], by linarith [(div_lt_iff₀ hp').mp hm.2]⟩]) hτ
  have hfc : InSmoothSobolevCore ω d (ofReal p) f := ⟨hf_cd.of_le (WithTop.coe_le_coe.mpr le_top),
    fun α => (((mlpBw hωm hω0 hωi hp0 ((continuous_mixedPartial (hf_cd.of_le (WithTop.coe_le_coe.mpr
    le_top)) α.2).sub (continuous_mixedPartial (hgNc N).1 α.2)).aestronglyMeasurable hτ.le (hf_ap _
    _ α.2)).1).add ((hgNc N).2 α)).ae_eq (ae_of_all _ fun z => by simp)⟩
  have h1 : ‖jetOfSmooth f hfc - jetOfSmooth (gN N) (hgNc N)‖ < ε / 2 := by
    have hle : ‖jetOfSmooth f hfc - jetOfSmooth (gN N) (hgNc N)‖ ^ p ≤ (τ * K ^ (1 / p)) ^ p := by
      rw [hsub, mul_rpow hτ.le (by positivity), one_div, rpow_inv_rpow hKp.le hp0.ne']
      refine (sum_le_card_nsmul Finset.univ _ (τ ^ p * ∫ z, ω z) fun α _ => (mlpBw hωm hω0 hωi hp0
        ((continuous_mixedPartial hfc.1 α.2).sub (continuous_mixedPartial (hgNc N).1
        α.2)).aestronglyMeasurable hτ.le (hf_ap _ _ α.2)).2).trans ?_
      rw [nsmul_eq_mul]; dsimp [K]; nlinarith [rpow_pos_of_pos hτ p]
    have h1' : ((τ * K ^ (1 / p)) ^ p) ^ (1 / p) = ε / 4 := by
      rw [one_div, rpow_rpow_inv (by positivity) hp0.ne', ← one_div]
      dsimp only [τ]; have := (rpow_pos_of_pos hKp (1 / p)).ne'; field_simp
    have := (rpow_le_rpow (by positivity) hle (one_div_nonneg.mpr hp0.le)).trans_eq h1'
    rw [one_div, rpow_rpow_inv (norm_nonneg _) hp0.ne'] at this; linarith
  have h2 : ‖jetOfSmooth (gN N) (hgNc N) - jetOfSmooth g hg‖ < ε / 2 := by
    have := rpow_lt_rpow (by positivity) hN (one_div_pos.mpr hp0)
    rwa [one_div, rpow_rpow_inv (norm_nonneg _) hp0.ne', rpow_rpow_inv (by positivity) hp0.ne']
      at this
  refine ⟨f, B₀ + 2, hfc, by dsimp [B₀]; linarith [Nat.cast_nonneg (α := ℝ) N], hf_cd, hfo, ?_⟩
  have := norm_add_le (jetOfSmooth f hfc - jetOfSmooth (gN N) (hgNc N)) (jetOfSmooth (gN N) (hgNc N)
    - jetOfSmooth g hg)
  rw [sub_add_sub_cancel] at this; linarith
private lemma expLinJet {σ : ℝ → ℝ} (hσ_m : Measurable σ) (hσp : ∀ y, 0 < σ y) (hσi : Integrable σ)
    (m : ℕ) {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] {t : ℝ} (ht : 0 ≤ t) :
    let v : ℝ × ℝ → ℝ := fun z => rexp (t * z.1)
    let I : ℝ := rexp ((p * t / 2) ^ 2) * (∫ x : ℝ, rexp (-x ^ 2)) * ∫ y, σ y
    (∀ a b z, mixedPartial (a, b) v z = if b = 0 then t ^ a * rexp (t * z.1) else 0) ∧
    0 < I ∧ Integrable (fun z => |v z| ^ p * productWeight σ z) ∧
    (∫ z, |v z| ^ p * productWeight σ z = I) ∧
    ∃ hv : InSmoothSobolevCore (productWeight σ) m (ofReal p) v,
      ‖jetOfSmooth v hv‖ ^ p = (∑ a ∈ range (m + 1), (t ^ a) ^ p) * I := by
  intro v I; have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmp : ∀ a b z, mixedPartial (a, b) v z = if b = 0 then t ^ a * rexp (t * z.1) else 0 := by
    have hx : ∀ a x, deriv^[a] (fun s => rexp (t * s)) x = t ^ a * rexp (t * x) := fun a => by
      induction a with
      | zero => simp
      | succ a ih =>
        intro x; rw [iterate_succ_apply', funext ih, pow_succ]
        exact ((((hasDerivAt_id x).const_mul t).exp).const_mul (t ^ a)).deriv.trans
          (by simp [id_eq]; ring)
    have hy : ∀ b y, deriv^[b] (fun _ : ℝ => (1 : ℝ)) y = if b = 0 then 1 else 0 := fun b => by
      rcases b with _ | b
      · intro _; simp
      · intro y; rw [iterate_succ_apply, show deriv (fun _ : ℝ => (1 :
          ℝ)) = 0 from funext fun s => deriv_const s (1 : ℝ)]
        induction b generalizing y with
        | zero => simp
        | succ b ih => simp [iterate_succ_apply', funext ih]
    intro a b z
    have := congrFun (mixedPartial_tensor a b (fun s => rexp (t * s)) (fun _ => 1)) z
    simp only [mul_one] at this; change mixedPartial _ (fun z => rexp (t * z.1)) z = _
    rw [this, hx, hy]; split_ifs <;> ring
  have hg0 : Integrable (fun x : ℝ => rexp (-x ^ 2)) := (integrable_expPowerWeight two_pos).congr
    (ae_of_all _ fun x => by simp [expPowerWeight, sq_abs])
  have hIp : 0 < I := mul_pos (mul_pos (exp_pos _) (itlPs (fun _ => exp_pos _) hg0)) (itlPs hσp hσi)
  have heq_f : (fun z : ℝ × ℝ => |v z| ^ p * productWeight σ z) = fun z =>
      (rexp ((p * t / 2) ^ 2) * rexp (-(z.1 - p * t / 2) ^ 2)) * σ z.2 := by
    ext z; dsimp [v, productWeight]
    rw [abs_of_pos (exp_pos _), rpow_def_of_pos (exp_pos _), log_exp, ← mul_assoc, ← exp_add,
      ← exp_add]; congr 2; ring
  have hxi : Integrable (fun x : ℝ => rexp ((p * t / 2) ^ 2) * rexp (-(x - p * t / 2) ^ 2)) :=
    (hg0.comp_sub_right (p * t / 2)).const_mul _
  have hvi : Integrable (fun z => |v z| ^ p * productWeight σ z) := heq_f ▸ hxi.mul_prod hσi
  have hvI : ∫ z, |v z| ^ p * productWeight σ z = I := by
    rw [heq_f]; exact (integral_prod_mul (μ := volume) (ν := volume) (fun x : ℝ => rexp ((p * t / 2)
      ^ 2) * rexp (-(x - p * t / 2) ^ 2)) σ).trans
      (by rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => rexp (-x ^ 2)) (p * t /
            2)])
  have hv : InSmoothSobolevCore (productWeight σ) m (ofReal p) v := ⟨((contDiff_const.mul
    contDiff_fst).exp).of_le (WithTop.coe_le_coe.mpr le_top), fun α => (memLp_productWeight_iff hσ_m
    hσp hp (contDiff_mixedPartial_infty _ _ ((contDiff_const.mul
    contDiff_fst).exp)).continuous.aestronglyMeasurable).mpr (by
          by_cases hb : (α.1.2 : ℕ) = 0
          · exact (hvi.const_mul ((t ^ (α.1.1 : ℕ)) ^ p)).congr (ae_of_all _ fun z => by
              dsimp; rw [hmp, if_pos hb, abs_mul, abs_of_nonneg (pow_nonneg ht _),
                mul_rpow (pow_nonneg ht _) (abs_nonneg _), mul_assoc])
          · exact (integrable_zero _ _ _).congr (ae_of_all _ fun z => by
              dsimp; rw [hmp, if_neg hb, abs_zero, zero_rpow hp0.ne', zero_mul]))⟩
  refine ⟨hmp, hIp, hvi, hvI, hv, ?_⟩
  have hwm : Measurable (productWeight σ) := ((continuous_exp.comp ((continuous_fst.pow
    2).neg)).measurable).mul (hσ_m.comp measurable_snd)
  rw [norm_jetOfSmooth_rpow hwm (fun z => mul_nonneg (exp_pos _).le (hσp z.2).le) m hp hv, sum_mul]
  let emb : Fin (m + 1) → MultiIndex m := fun a => ⟨(a, 0), by simp; omega⟩
  rw [← Finset.sum_subset (Finset.filter_subset (fun α : MultiIndex m => (α.1.2 : ℕ) = 0)
    Finset.univ) (fun α _ h =>
    by rw [Finset.mem_filter] at h; simp [hmp, not_and.mp h (Finset.mem_univ α), zero_rpow
    hp0.ne']),
    show (Finset.univ.filter fun α : MultiIndex m => (α.1.2 : ℕ) = 0) =
      Finset.univ.image emb from by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      exact ⟨fun h => ⟨α.1.1, Subtype.ext (Prod.ext rfl (Fin.ext h.symm))⟩,
        by rintro ⟨a, rfl⟩; rfl⟩,
    Finset.sum_image fun a _ b _ h => congrArg (fun α : MultiIndex m => α.1.1) h,
    Finset.sum_range]
  refine sum_congr rfl fun a _ => ?_
  rw [← hvI, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp [emb]; rw [hmp, if_pos rfl, abs_mul, abs_of_nonneg (pow_nonneg ht _), mul_rpow (pow_nonneg
    ht _) (abs_nonneg _), mul_assoc]
private lemma collIntTen {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) (hσi : Integrable σ)
    (m : ℕ) (tj : ℕ → ℝ) (step : ℝ) :
    let collar : ℕ → Set ℝ := fun n => ⋃ j ∈ range (m + 1), {y : ℝ | 0 < |y - tj j| ∧ |y - tj j| <
      step / (4 * ((n : ℝ) + 1))}
    (∀ n, MeasurableSet (collar n)) ∧
      Tendsto (fun n => ∫ y, (collar n).indicator σ y) atTop (nhds 0) := by
  intro collar
  have hcm : ∀ n, MeasurableSet (collar n) := fun n => Finset.measurableSet_biUnion _ fun _ _ =>
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).measurableSet.inter
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).measurableSet
  refine ⟨hcm, ?_⟩; rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_of_dominated_convergence σ (fun n => (hσm.indicator (hcm
    n)).aestronglyMeasurable) hσi
    (fun n => ae_of_all _ fun y => by
      rw [norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun u _ => (hσp u).le) y)]
      by_cases h : y ∈ collar n <;> [simp [indicator_of_mem h]; simp [indicator_of_notMem h, (hσp
        y).le]])
    (ae_of_all _ fun y => tendsto_const_nhds.congr' ?_)
  have hpt : ∀ j ∈ range (m + 1), ∀ᶠ n : ℕ in atTop,
      ¬(0 < |y - tj j| ∧ |y - tj j| < step / (4 * ((n : ℝ) + 1))) := fun j _ => by
    by_cases hy : 0 < |y - tj j|
    · obtain ⟨N, hN⟩ := exists_nat_gt (step / (4 * |y - tj j|))
      refine eventually_atTop.mpr ⟨N, fun n hn ⟨_, h2⟩ => not_lt.mpr ?_ h2⟩
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity)).mp (hN.trans
        (show (N : ℝ) < (n : ℝ) + 1 by exact_mod_cast Nat.lt_succ_of_le hn))
      nlinarith
    · exact Eventually.of_forall fun _ h => hy h.1
  filter_upwards [(eventually_all_finset _).mpr hpt] with n hn
  exact (indicator_of_notMem (fun hm => by
    rcases mem_iUnion₂.mp hm with ⟨j, hj, h⟩; exact hn j hj h) σ).symm
private lemma taylPolIteDer (k : ℕ) (y₀ : ℝ) (c : ℕ → ℝ) (r : ℕ) (hr : r ≤ k) : deriv^[r] (fun y =>
    ∑ l ∈ range k, c l * ((y - y₀) ^ l / (l.factorial : ℝ))) =
      fun y => ∑ i ∈ range (k - r), c (r + i) * ((y - y₀) ^ i / (i.factorial : ℝ)) := by
  revert hr; induction r with
  | zero => intro _; simp
  | succ r ihr =>
    intro hr; rw [iterate_succ_apply', ihr (Nat.le_of_succ_le hr)]; ext y
    rw [show (fun s => ∑ i ∈ range (k - r), c (r + i) * ((s - y₀) ^ i / (i.factorial :
      ℝ))) = fun s => c r + ∑ i ∈ range (k - (r + 1)),
        c (r + 1 + i) * ((s - y₀) ^ (i + 1) / ((i + 1).factorial : ℝ)) from funext fun s => by
      rw [show k - r = (k - (r + 1)) + 1 by omega, sum_range_succ', add_comm]
      simp only [add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact congrArg (c r + ·) (sum_congr rfl fun i _ =>
        by rw [show r + (i + 1) = r + 1 + i by omega])]
    exact ((hasDerivAt_const y (c r)).add (HasDerivAt.fun_sum fun i _ => (((((hasDerivAt_id
      y).sub_const y₀).pow (i + 1)).div_const ((i + 1).factorial : ℝ)).const_mul
        (c (r + 1 + i))).congr_deriv (by
          rw [Nat.factorial_succ]; push_cast; dsimp only [id_eq]
          have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (i.factorial : ℝ) ≠ 0 := by positivity
          field_simp))).deriv.trans (zero_add _)
private lemma piecTayMp (k m : ℕ) {D : ℕ × ℕ → ℝ × ℝ → ℝ} (hGd : ContDiff ℝ (⊤ : ℕ∞) (D (0, 0)))
    (hGeq : ∀ a b, mixedPartial (a, b) (D (0, 0)) = D (a, b)) (tj : ℕ → ℝ) {χ : ℕ → ℝ → ℝ} (hχc : ∀
    j, ContDiff ℝ (⊤ : ℕ∞) (χ j)) :
    let term : ℕ → ℕ → ℝ × ℝ → ℝ := fun j l w => D (0, l) (w.1, tj j) * (((w.2 - tj j) ^ l /
      (l.factorial : ℝ)) * χ j w.2)
    let P : ℕ → ℕ → ℕ → ℝ × ℝ → ℝ := fun a q j z => ∑ i ∈ range (k - q), D (a, q + i) (z.1, tj j) *
      ((z.2 - tj j) ^ i / (i.factorial : ℝ))
    ∀ a b, a + b ≤ k → ∀ z, mixedPartial (a, b) (fun z => ∑ j ∈ range m, ∑ l ∈ range k, term j l z)
      z = (∑ j ∈ range m, P a b j z * χ j z.2) + ∑ j ∈ range m, ∑ s ∈ Finset.Icc 1 b,
          (b.choose s : ℝ) * P a (b - s) j z * deriv^[s] (χ j) z.2 := by
  intro term P; have hpoly_d := taylPolIteDer k
  have htc : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (term j l) := fun j l => ((hGeq 0 l ▸
    contDiff_mixedPartial_infty 0 l hGd).comp (contDiff_fst.prodMk contDiff_const)).mul
    ((((contDiff_snd.sub contDiff_const).pow l).div_const _).mul ((hχc j).comp contDiff_snd))
  have hms : ∀ (s : Finset ℕ) (F : ℕ → ℝ × ℝ → ℝ), (∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F i)) → ∀ a b z,
    mixedPartial (a, b) (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, mixedPartial (a, b) (F i)
        z := by
    intro s F hF
    have hx : ∀ a, partialX^[a] (fun w => ∑ i ∈ s, F i w) = fun w => ∑ i ∈ s, partialX^[a] (F i) w
      := fun a => by
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [iterate_succ_apply', ih]; ext w
        exact (HasDerivAt.fun_sum fun i hi => by
          rw [iterate_succ_apply']
          exact (((contDiff_mixedPartial_infty a 0 (hF i hi)).comp (contDiff_id.prodMk
            contDiff_const)).differentiable (by simp) w.1).hasDerivAt).deriv
    intro a b; induction b with
    | zero => exact fun z => congrFun (hx a) z
    | succ b ih =>
      intro z; unfold mixedPartial; rw [iterate_succ_apply']
      change deriv (fun y => mixedPartial (a, b) (fun w => ∑ i ∈ s, F i w) (z.1, y)) z.2 = _
      rw [funext fun y => ih (z.1, y)]
      exact (HasDerivAt.fun_sum fun i hi => by
        unfold mixedPartial; rw [iterate_succ_apply']
        exact (((contDiff_mixedPartial_infty a b (hF i hi)).comp (contDiff_const.prodMk
          contDiff_id)).differentiable (by simp) z.2).hasDerivAt).deriv
  have hdx : ∀ l a x y₀, deriv^[a] (fun s => D (0, l) (s, y₀)) x = D (a, l) (x, y₀) := by
    intro l a; induction a with
    | zero => intro _ _; rfl
    | succ a ih =>
      intro x y₀; rw [iterate_succ_apply', funext fun s => ih s y₀, ← hGeq a l, ← hGeq (a + 1) l]
      have hcm : ∀ j (w : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) w → partialX (partialY^[j] w) =
        partialY^[j] (partialX w) := by
        intro j; induction j with
        | zero => intro _ _; rfl
        | succ j ihj =>
          intro w hw; rw [iterate_succ_apply', iterate_succ_apply', ← ihj w hw]
          exact partialX_partialY_comm ((contDiff_mixedPartial_infty 0 j hw).of_le
            (WithTop.coe_le_coe.mpr le_top))
      have hc := congrFun (hcm l _ (contDiff_mixedPartial_infty a 0 hGd)) (x, y₀)
      change partialX (mixedPartial (a, l) (D (0, 0))) (x, y₀) = partialY^[l] (partialX
        (partialX^[a] (D (0, 0)))) (x, y₀) at hc
      rwa [← iterate_succ_apply' partialX a (D (0, 0))] at hc
  intro a b hab z; rw [hms _ _ (fun j _ => ContDiff.sum fun l _ => htc j l), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_; rw [hms _ _ (fun l _ => htc j l)]
  have h1 : ∀ l ∈ range k, mixedPartial (a, b) (term j l) z = D (a, l) (z.1, tj j) * deriv^[b] (fun
    y => ((y - tj j) ^ l / (l.factorial : ℝ)) * χ j y) z.2 := fun l _ => (congrFun
    (mixedPartial_tensor a b (fun s => D (0, l) (s, tj j)) (fun y => ((y - tj j) ^ l / (l.factorial
    : ℝ)) * χ j y)) z).trans (by rw [hdx l a z.1 (tj j)])
  have hit : ∀ r, deriv^[r] (fun y => (∑ l ∈ range k, D (a, l) (z.1, tj j) * ((y - tj j) ^ l /
    (l.factorial : ℝ))) * χ j y) = fun y => ∑ l ∈ range k, D (a, l) (z.1, tj j) *
        deriv^[r] (fun s => ((s - tj j) ^ l / (l.factorial : ℝ)) * χ j s) y := fun r => by
    induction r with
    | zero => ext y; simp [sum_mul, mul_assoc]
    | succ r ihr =>
      rw [iterate_succ_apply', ihr]; ext y
      exact (HasDerivAt.fun_sum fun l _ => by
        rw [iterate_succ_apply']
        exact (((contDiff_iterate_deriv ((((contDiff_id.sub contDiff_const).pow l).div_const _).mul
          (hχc j)) r).differentiable (by simp) y).hasDerivAt.const_mul _)).deriv
  let pf : ℝ → ℝ := fun y => ∑ l ∈ range k, D (a, l) (z.1, tj j) * ((y - tj j) ^ l / (l.factorial :
    ℝ))
  have hmb := congrFun (iterate_deriv_mul b (f := pf) (g := χ j) ((ContDiff.sum fun l _ =>
    contDiff_const.mul (((contDiff_id.sub contDiff_const).pow l).div_const _)).of_le
    (WithTop.coe_le_coe.mpr le_top)) ((hχc j).of_le (WithTop.coe_le_coe.mpr le_top))) z.2
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hmb
  rw [sum_congr rfl h1, ← congrFun (hit b) z.2, show (fun y => pf y * χ j y) = pf * χ j from rfl,
    hmb,
    show range (b + 1) = insert 0 (Finset.Icc 1 b) by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    sum_insert (by simp)]
  exact congrArg₂ (· + ·) (by simp [P, pf, hpoly_d (tj j) _ b (by omega)])
    (sum_congr rfl fun s hs => by
      have := Finset.mem_Icc.mp hs; dsimp only [pf, P]
      rw [hpoly_d (tj j) _ (b - s) (by omega), mul_assoc])
private lemma proP5 {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) (hσi : Integrable σ) {k :
    ℕ} (hk : 1 ≤ k) {p C : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] (hC : C ∈ hardyAdmissibleConstants
    2 p) (hcut : HasVanishingDerivativeCutoffs σ k p) (ambR : SobolevJet (productWeight σ) (k - 1)
    (ofReal p) →L[ℝ] SobolevJet (productWeight σ) k (ofReal p)) (hR_apply : ∀ (U : SobolevJet
    (productWeight σ) (k - 1) (ofReal p)) (α : MultiIndex k), (ambR U).ofLp α = if ha : (α.1.1 : ℕ)
    = 0 then if hb : (α.1.2 : ℕ) ≤ k - 1 then planarHardyCLM hσm hσp hp hC (U.ofLp ⟨(0, ⟨α.1.2,
    by omega⟩), by simpa using hb⟩)
          else 0
        else U.ofLp ⟨(⟨(α.1.1 : ℕ) - 1, by have := α.2; omega⟩,
            ⟨α.1.2, by have := α.2; omega⟩), by have := α.2; dsimp; omega⟩)
    (f : ℝ × ℝ → ℝ) (B : ℝ)
    (hf : InSmoothSobolevCore (productWeight σ) (k - 1) (ofReal p) f)
    (hB1 : 1 ≤ B) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfo : ∀ z ∉ Ioo (-B) B ×ˢ Ioo (-B) B, f z = 0) :
    ambR (jetOfSmooth f hf) ∈ weightedSobolevSpace (productWeight σ) k (ofReal p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htr : (ofReal p).toReal = p := toReal_ofReal hp0.le; let ω := productWeight σ
  let S := planarHardyCLM hσm hσp hp hC
  have hωm : Measurable ω := (continuous_exp.comp ((continuous_fst.pow 2).neg)).measurable.mul
    (hσm.comp measurable_snd)
  have hωp : ∀ z, 0 < ω z := fun z => mul_pos (exp_pos _) (hσp z.2)
  have hω0 : ∀ z, 0 ≤ ω z := fun z => (hωp z).le
  have hgnt : Integrable (fun x : ℝ => rexp (-x ^ 2)) :=
    (integrable_expPowerWeight two_pos).congr (ae_of_all _ fun x => by
      rw [expPowerWeight, rpow_two, sq_abs])
  have hωi : Integrable ω := hgnt.mul_prod hσi; have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let D : ℕ × ℕ → ℝ × ℝ → ℝ := fun ab => if ab.1 = 0 then planarHardy (mixedPartial (0, ab.2) f)
    else mixedPartial (ab.1 - 1, ab.2) f
  obtain ⟨hGd, hGmp⟩ := plaP6 hf_cd
  have hGeq : ∀ a b, mixedPartial (a, b) (D (0, 0)) = D (a, b) := hGmp
  have hDc : ∀ a b, Continuous (D (a, b)) := fun a b => (hGeq a b ▸ contDiff_mixedPartial_infty a b
    hGd).continuous
  have hf_z : ∀ a b z, z ∉ Icc (-B) B ×ˢ Icc (-B) B → mixedPartial (a, b) f z = 0 := fun a b z hz =>
    mixP3 (isClosed_Icc.prod isClosed_Icc) (fun w hw => hfo w fun hm => hw ⟨Ioo_subset_Icc_self
    hm.1, Ioo_subset_Icc_self hm.2⟩) a b hz
  have hDo : ∀ a b z, z.2 ∉ Ioo (-B) B → D (a, b) z = 0 := by
    have hcl : ∀ a b z, z.2 ∉ Ioo (-B) B → mixedPartial (a, b) f z = 0 := fun a b z hz => by
      by_cases hc : z.2 ∈ Icc (-B) B
      · refine tendsto_nhds_unique (((contDiff_mixedPartial_infty a b hf_cd).continuous.tendsto
          z).comp
          (Tendsto.prodMk_nhds tendsto_const_nhds (by
            simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (if z.2
              = -B then (-1 : ℝ) else 1)).const_add z.2)))
          (tendsto_const_nhds.congr fun n => (hf_z a b _ fun hm => ?_).symm)
        have hd : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        by_cases he : z.2 = -B
        · have h1 := hm.2.1; dsimp only at h1; rw [if_pos he, he] at h1; rw [one_div] at hd;
            linarith
        · have heB : z.2 = B := le_antisymm hc.2 (not_lt.mp fun h => hz ⟨lt_of_le_of_ne hc.1
            (Ne.symm he), h⟩)
          have h2 := hm.2.2; dsimp only at h2; rw [if_neg he, heB] at h2; rw [one_div] at hd;
            linarith
      · exact hf_z a b z fun hm => hc hm.2
    intro a b z hz; dsimp only [D]; split_ifs
    · simp [planarHardy, hardyOp, fun t => hcl 0 b (t, z.2) hz]
    · exact hcl (a - 1) b z hz
  have hD1 : ∀ ab : Fin (k + 1) × Fin (k + 1), ∃ K ≥ (1 : ℝ), ∀ z, |D (ab.1, ab.2) z| ≤ K := fun ab
    => by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc
      (-B) B ×ˢ Icc (-B) B) (contDiff_mixedPartial_infty ((ab.1 : ℕ) - 1) ab.2
      hf_cd).continuous.continuousOn
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc
      (-B) B ×ˢ Icc (-B) B) (contDiff_mixedPartial_infty 0 ab.2 hf_cd).continuous.continuousOn
    let gB := (Icc (-B) B).indicator fun _ : ℝ => max M₁ 0
    have hgi : Integrable gB := (integrableOn_const (by simp)).integrable_indicator
      measurableSet_Icc
    refine ⟨max 1 (max M₀ (2 * B * max M₁ 0)), le_max_left _ _, fun z => ?_⟩
    dsimp only [D]; split_ifs
    · have hiu : |∫ t in 0..z.1, mixedPartial (0, ab.2) f (t, z.2)| ≤
          ∫ t in uIoc 0 z.1, |mixedPartial (0, ab.2) f (t, z.2)| := by
        rcases le_total 0 z.1 with hx | hx <;> [rw [integral_of_le hx, uIoc_of_le hx];
           rw [integral_of_ge hx, abs_neg, uIoc_of_ge hx]] <;>
          exact norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      refine (hiu.trans (((setIntegral_mono_on (((contDiff_mixedPartial_infty 0 ab.2
        hf_cd).continuous.comp (continuous_id.prodMk
        continuous_const)).abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        hgi.integrableOn measurableSet_Ioc fun t _ => ?_).trans (setIntegral_le_integral hgi
        (ae_of_all _ fun t => indicator_nonneg (fun _ _ => le_max_right _ _) t))).trans_eq
        ?_)).trans ((le_max_right _ _).trans (le_max_right _ _))
      · dsimp only [comp_apply, id_eq]
        by_cases ht : (t, z.2) ∈ Icc (-B) B ×ˢ Icc (-B) B
        · rw [show gB t = max M₁ 0 from indicator_of_mem ht.1 _]
          exact (norm_eq_abs _ ▸ hM₁ _ ht).trans (le_max_left _ _)
        · rw [hf_z 0 ab.2 _ ht, abs_zero]; exact indicator_nonneg (fun _ _ => le_max_right _ _) t
      · rw [integral_indicator measurableSet_Icc, setIntegral_const,
          volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    · by_cases hz : z ∈ Icc (-B) B ×ˢ Icc (-B) B
      · exact (norm_eq_abs _ ▸ hM₀ z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [hf_z _ _ z hz, abs_zero]; exact zero_le_one.trans (le_max_left _ _)
  choose Kf hK1 hKf using hD1; let M : ℝ := Finset.univ.sup' Finset.univ_nonempty Kf
  have hM1 : 1 ≤ M := (hK1 (0, 0)).trans (Finset.le_sup' Kf (Finset.mem_univ (0, 0)))
  have hM : ∀ a ≤ k, ∀ b ≤ k, ∀ z, |D (a, b) z| ≤ M := fun a ha b hb z => (hKf (⟨a, by omega⟩,
    ⟨b, by omega⟩) z).trans (Finset.le_sup' Kf (Finset.mem_univ _))
  have hcard_pos : (0 : ℝ) < (Fintype.card (MultiIndex k) : ℝ) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨⟨(0, 0), Nat.zero_le k⟩⟩)
  have hIgp : 0 < ∫ x : ℝ, rexp (-x ^ 2) := itlPs (fun _ => exp_pos _) hgnt
  have hIωp : 0 < ∫ z, ω z := (integral_prod_mul (μ := volume) (ν := volume) (fun x : ℝ => rexp (-x
    ^ 2)) σ).symm ▸ mul_pos hIgp (itlPs hσp hσi)
  rw [mem_weightedSobolevSpace_iff, Metric.mem_closure_iff]; intro ε hε
  let τ : ℝ := ε ^ p / (3 * (2 : ℝ) ^ p * (Fintype.card (MultiIndex k) : ℝ))
  have hτ : 0 < τ := div_pos (rpow_pos_of_pos hε p) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max (2 * B) (2 * B * M * ((∫ z, ω z) / τ) ^ (1 / p)))
  let m : ℕ := m₀ + 1; have hmp : 0 < m := Nat.succ_pos m₀
  have hm_gt : max (2 * B) (2 * B * M * ((∫ z, ω z) / τ) ^ (1 / p)) < (m : ℝ) := hm₀.trans
    (Nat.cast_lt.mpr m₀.lt_succ_self)
  let step : ℝ := 2 * B / (m : ℝ)
  have hstp : 0 < step := div_pos (by positivity) (Nat.cast_pos.mpr hmp)
  have hstep_le1 : step ≤ 1 := (div_le_one (Nat.cast_pos.mpr hmp)).mpr ((le_max_left _ _).trans
    hm_gt.le)
  have hstep_small : (M * step) ^ p * ∫ z, ω z < τ := by
    have h1 : M * step < (τ / ∫ z, ω z) ^ (1 / p) := by
      rw [show M * step = 2 * B * M / (m :
        ℝ) by dsimp [step]; ring, div_lt_iff₀ (Nat.cast_pos.mpr hmp)]
      have hmul := mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt hm_gt) (rpow_pos_of_pos
        (div_pos hτ hIωp) (1 / p))
      rwa [mul_assoc, ← mul_rpow (by positivity) (by positivity),
        div_mul_div_cancel₀ hτ.ne', div_self hIωp.ne', one_rpow, mul_one, mul_comm (m : ℝ)] at hmul
    have h2 := rpow_lt_rpow (by positivity) h1 hp0
    rwa [one_div, rpow_inv_rpow (by positivity) hp0.ne', lt_div_iff₀ hIωp] at h2
  let tj : ℕ → ℝ := fun j => -B + (j : ℝ) * step
  have htj : ∀ j, tj (j + 1) - tj j = step := fun j => by dsimp [tj]; push_cast; ring
  have hpw1 : ∀ {u : ℝ} (i : ℕ), 0 ≤ u → u ≤ 1 → |u ^ i / (i.factorial : ℝ)| ≤ 1 := fun i h0 h1 =>
    by
    rw [abs_of_nonneg (div_nonneg (pow_nonneg h0 i) (Nat.cast_nonneg _))]
    exact (div_le_self (pow_nonneg h0 i) (Nat.one_le_cast.mpr i.factorial_pos)).trans (pow_le_one₀
      h0 h1)
  let Mp : ℝ := (k : ℝ) * M + M; have hMp_pos : 0 < Mp := by dsimp [Mp]; positivity
  let collar : ℕ → Set ℝ := fun n => ⋃ j ∈ range (m + 1), {y : ℝ | 0 < |y - tj j| ∧ |y - tj j| <
    step / (4 * ((n : ℝ) + 1))}
  obtain ⟨hcm, hcol_tend⟩ := collIntTen hσm hσp hσi m tj step
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hcol_tend.eventually (gt_mem_nhds (show 0 < τ / (Mp ^ p *
    ∫ x : ℝ, rexp (-x ^ 2)) by positivity)))
  let η : ℝ := step / (4 * ((n₀ : ℝ) + 1)); have hηp : 0 < η := div_pos hstp (by positivity)
  let Ccb : ℝ := ((k.factorial : ℝ) + 1) * (k : ℝ) * M; have hCcp : 0 < Ccb := by
    have := Nat.cast_pos (α := ℝ).mpr hk; have := Nat.cast_pos (α := ℝ).mpr k.factorial_pos;
      positivity
  let K₂ : ℝ := (m : ℝ) ^ p * ((k : ℝ) ^ p + 1) * Ccb ^ p
  have hK₂_pos : 0 < K₂ := by have := Nat.cast_pos (α := ℝ).mpr hmp; positivity
  let δcut : ℝ := τ / (K₂ * (∫ x : ℝ, rexp (-x ^ 2)) * (m : ℝ) * (k : ℝ))
  have hδcut : 0 < δcut := by
    have := Nat.cast_pos (α := ℝ).mpr hmp; have := Nat.cast_pos (α := ℝ).mpr hk; positivity
  choose χ hχc hχo hχb hχ_1 hχ_int using fun j : ℕ => hcut (a := tj j) (b := tj (j + 1)) hηp (by
        rw [htj]; dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith only [hstp,
          Nat.cast_nonneg (α := ℝ) n₀]) hδcut
  have hχz : ∀ j s y, y ∉ Icc (tj j) (tj (j + 1)) → deriv^[s] (χ j) y = 0 := fun j s y hy => iter2
    isClosed_Icc (fun u hu => hχo j u fun h => hu (Ioo_subset_Icc_self h)) s hy
  have hχ_bd : ∀ j s, ∃ K ≥ (0 : ℝ), ∀ y, |deriv^[s] (χ j) y| ≤ K := fun j s => by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (tj j) (tj (j + 1)))
      (contDiff_iterate_deriv (hχc j) s).continuous.continuousOn
    refine ⟨max K 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (tj j) (tj (j + 1))
    · exact (norm_eq_abs _ ▸ hK y hy).trans (le_max_left _ _)
    · rw [hχz j s y hy, abs_zero]; exact le_max_right _ _
  let term : ℕ → ℕ → ℝ × ℝ → ℝ := fun j l w => D (0, l) (w.1, tj j) * (((w.2 - tj j) ^ l /
    (l.factorial : ℝ)) * χ j w.2)
  have htc : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (term j l) := fun j l => ((hGeq 0 l ▸
    contDiff_mixedPartial_infty 0 l hGd).comp (contDiff_fst.prodMk contDiff_const)).mul
    ((((contDiff_snd.sub contDiff_const).pow l).div_const _).mul ((hχc j).comp contDiff_snd))
  let H : ℝ × ℝ → ℝ := fun z => ∑ j ∈ range m, ∑ l ∈ range k, term j l z
  have hHd : ContDiff ℝ (⊤ : ℕ∞) H := ContDiff.sum fun j _ => ContDiff.sum fun l _ => htc j l
  let P : ℕ → ℕ → ℕ → ℝ × ℝ → ℝ := fun a q j z => ∑ i ∈ range (k - q), D (a, q + i) (z.1, tj j) *
    ((z.2 - tj j) ^ i / (i.factorial : ℝ))
  have hPl : ∀ {a q j z}, a ≤ k → q ≤ k → z.2 ∈ Icc (tj j) (tj (j + 1)) → |P a q j z| ≤ (k - q : ℕ)
    * M := by
    intro a q j z ha hq hy
    have hs : 0 ≤ z.2 - tj j ∧ z.2 - tj j ≤ 1 := ⟨by linarith [hy.1], by linarith [hy.2, htj j]⟩
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ M fun i hi => ?_)).trans_eq
      (by rw [card_range, nsmul_eq_mul])
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hpw1 i hs.1 hs.2)).trans (hM a ha (q
      + i) (by have := Finset.mem_range.mp hi; omega) _)
  have hH_mp := piecTayMp k m hGd hGeq tj hχc; choose Kχ hKχ0 hKχ using hχ_bd
  have hHc : InSmoothSobolevCore ω k (ofReal p) H := ⟨hHd.of_le (WithTop.coe_le_coe.mpr le_top), fun
    α => by
    let a : ℕ := α.1.1; let b : ℕ := α.1.2; have ha : a ≤ k := by have := α.2; omega
    have hb : b ≤ k := by have := α.2; omega
    refine (mlpBw hωm hω0 hωi hp0 (contDiff_mixedPartial_infty a b
      hHd).continuous.aestronglyMeasurable (M := ∑ j ∈ range m, ((k : ℝ) * M + ∑ s ∈ Finset.Icc 1 b,
      (b.choose s : ℝ) * ((k : ℝ) * M) * Kχ j s)) (sum_nonneg fun j _ => add_nonneg (by positivity)
        (sum_nonneg fun s _ => mul_nonneg (by positivity) (hKχ0 j s))) fun z => ?_).1
    rw [hH_mp a b α.2 z, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (abs_add_le _ _).trans (add_le_add
      ?_ ?_))
    · by_cases hy : z.2 ∈ Ioo (tj j) (tj (j + 1))
      · rw [abs_mul, abs_of_nonneg (hχb j z.2).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hχb j z.2).2).trans ((hPl ha hb
          (Ioo_subset_Icc_self hy)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k
          b)) (by linarith)))
      · rw [hχo j z.2 hy, mul_zero, abs_zero]; positivity
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
      by_cases hy : z.2 ∈ Icc (tj j) (tj (j + 1))
      · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((hPl ha (by omega) hy).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by linarith)))
          (Nat.cast_nonneg _)) (hKχ j s z.2) (abs_nonneg _) (by positivity)
      · rw [hχz j s z.2 hy, mul_zero, abs_zero]; exact mul_nonneg (by positivity) (hKχ0 j s)⟩
  refine ⟨jetOfSmooth H hHc, ⟨H, hHc, rfl⟩, ?_⟩; rw [dist_eq_norm]
  have hcomp_lt : ∀ α : MultiIndex k, ‖(jetOfSmooth H hHc - ambR (jetOfSmooth f hf)).ofLp α‖ ^ p <
    (2 : ℝ) ^ p * (3 * τ) := fun α =>
        by
    let a : ℕ := α.1.1; let b : ℕ := α.1.2; have hal : a ≤ k := by have := α.2; omega
    have hbl : b ≤ k := by have := α.2; omega
    let trg : ℝ × ℝ → ℝ := if a = 0 ∧ b = k then 0 else D (a, b)
    have htgm : MemLp trg (ofReal p) (weightMeasure ω) := (mlpBw hωm hω0 hωi hp0
      (by dsimp [trg]; split_ifs; exacts [aestronglyMeasurable_const, (hDc a
            b).aestronglyMeasurable])
        (by linarith : 0 ≤ M) fun z => by
          dsimp [trg]; split_ifs; · rw [Pi.zero_apply, abs_zero]; linarith
          · exact hM a hal b hbl z).1
    have hcoe_eq : (ambR (jetOfSmooth f hf)).ofLp α = htgm.toLp trg := by
      rw [hR_apply]; by_cases ha : a = 0
      · rw [dif_pos ha]; by_cases hb : b ≤ k - 1
        · rw [dif_pos hb, Lp.ext_iff]
          let β : MultiIndex (k - 1) := ⟨(⟨0, Nat.succ_pos _⟩, ⟨b, Nat.lt_succ_of_le hb⟩),
            by simp [hb]⟩
          have h1 := MemLp.coeFn_toLp (hf.2 β)
          unfold weightMeasure at h1; rw [EventuallyEq, ae_withDensity_iff hωm.ennreal_ofReal] at h1
          have hp2 := Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ :=
            (volume : Measure ℝ)) (ν := (volume : Measure ℝ))) (Measure.ae_ae_of_ae_prod
            ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure
            ℝ))).quasiMeasurePreserving.ae (h1.mono fun z hz => hz (ofReal_pos.mpr (hωp z)).ne')))
          refine ((planCoe hσm hσp hp hC _).trans ?_).trans ((EventuallyEq.of_eq (show planarHardy
            (mixedPartial (0, b) f) = trg
            by dsimp only [trg, D]; rw [if_neg (fun h : a = 0 ∧ b = k => by omega), if_pos
            ha])).trans (MemLp.coeFn_toLp htgm).symm)
          unfold weightMeasure; rw [EventuallyEq, ae_withDensity_iff hωm.ennreal_ofReal]
          exact hp2.mono fun z hz _ => intervalIntegral.integral_congr_ae (hz.mono fun t ht _ => ht)
        · rw [dif_neg hb, Lp.ext_iff]
          exact (Lp.coeFn_zero _ _ _).trans ((EventuallyEq.of_eq
            (by dsimp [trg]; rw [if_pos ⟨ha, by omega⟩])).trans (MemLp.coeFn_toLp htgm).symm)
      · rw [dif_neg ha, Lp.ext_iff]
        let β : MultiIndex (k - 1) := ⟨(⟨a - 1, by omega⟩, ⟨b, by omega⟩), by simp; omega⟩
        exact (MemLp.coeFn_toLp (hf.2 β)).trans ((EventuallyEq.of_eq
          (by dsimp [trg, D]; rw [if_neg fun h => ha h.1, if_neg ha])).trans (MemLp.coeFn_toLp
          htgm).symm)
    have hlp : (jetOfSmooth H hHc - ambR (jetOfSmooth f hf)).ofLp α =
        ((hHc.2 α).sub htgm).toLp (mixedPartial (a, b) H - trg) := by
      change (hHc.2 α).toLp _ - (ambR (jetOfSmooth f hf)).ofLp α = _; rw [hcoe_eq, Lp.ext_iff]
      exact (Lp.coeFn_sub _ _).trans (((MemLp.coeFn_toLp _).sub (MemLp.coeFn_toLp _)).trans
        (MemLp.coeFn_toLp _).symm)
    rw [hlp, nrmLp hωm hω0 hp0]
    let E₁ : ℝ × ℝ → ℝ := fun z => (∑ j ∈ range m, P a b j z * χ j z.2) - trg z
    let E₂ : ℝ × ℝ → ℝ := fun z => ∑ j ∈ range m, ∑ s ∈ Finset.Icc 1 b, (b.choose s : ℝ) * P a (b -
      s) j z * deriv^[s] (χ j) z.2
    have hE₁_ae : ∀ᵐ z : ℝ × ℝ, |E₁ z| ^ p * ω z ≤
        (M * step) ^ p * ω z + Mp ^ p * rexp (-z.1 ^ 2) * (collar n₀).indicator σ z.2 := by
      refine (Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := (volume :
        Measure ℝ)) (ν := (volume : Measure ℝ))) (compl_mem_ae_iff.mpr (Set.Finite.measure_zero
        ((range (m + 1)).image tj).finite_toSet volume))).mono fun z hny => ?_
      have hn2 : 0 ≤ Mp ^ p * rexp (-z.1 ^ 2) * (collar n₀).indicator σ z.2 := mul_nonneg
        (by positivity) (indicator_nonneg (fun y _ => (hσp y).le) z.2)
      by_cases hy : z.2 ∈ Ioo (-B) B
      · let j₀ : ℕ := Nat.floor ((z.2 + B) / step)
        have hnn : 0 ≤ (z.2 + B) / step := div_nonneg (by linarith [hy.1]) hstp.le
        have hj₀m : j₀ < m := (Nat.floor_lt hnn).mpr ((div_lt_iff₀ hstp).mpr
          (by dsimp [step]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hmp.ne')]; linarith [hy.2]))
        have hj₀ : j₀ ∈ range m := Finset.mem_range.mpr hj₀m
        have h1 : tj j₀ ≤ z.2 := by dsimp [tj]; linarith [(le_div_iff₀ hstp).mp (Nat.floor_le hnn)]
        have h2 : z.2 < tj (j₀ + 1) := by
          dsimp [tj]; push_cast; linarith [(div_lt_iff₀ hstp).mp (Nat.lt_floor_add_one ((z.2 + B) /
            step))]
        have hyj : z.2 ∈ Ioo (tj j₀) (tj (j₀ + 1)) := ⟨lt_of_le_of_ne h1 fun e => hny
          (Finset.mem_image.mpr ⟨j₀, Finset.mem_range.mpr (by omega), e⟩), h2⟩
        have hsum1 : ∑ j ∈ range m, P a b j z * χ j z.2 = P a b j₀ z * χ j₀ z.2 :=
          sum_eq_single j₀ (fun j _ hne => by
            rw [hχo j z.2 fun hm => (lt_or_gt_of_ne hne).elim (fun h =>
              by dsimp [tj] at hm hyj; nlinarith only [Nat.cast_le (α := ℝ).mpr h, hm.2, hyj.1,
              hstp])
              (fun h =>
                by dsimp [tj] at hm hyj; nlinarith only [Nat.cast_le (α := ℝ).mpr h, hyj.2, hm.1,
                hstp]),
              mul_zero]) fun h => (h hj₀).elim
        by_cases hplt : z.2 ∈ Icc (tj j₀ + η) (tj (j₀ + 1) - η)
        · have hbd : |E₁ z| ≤ M * step := by
            dsimp only [E₁]; rw [hsum1, hχ_1 j₀ z.2 hplt, mul_one]
            by_cases hbk : b = k
            · dsimp [trg, P]; rw [if_pos ⟨by omega, hbk⟩, hbk, Nat.sub_self]; simp
                only [Finset.range_zero, Finset.sum_empty, Pi.zero_apply, sub_self, abs_zero];
                positivity
            · dsimp only [trg, P]; rw [if_neg fun h => hbk h.2, abs_sub_comm]
              have hit : ∀ i y, deriv^[i] (fun s => D (a, b) (z.1, s)) y = D (a, b + i) (z.1, y) :=
                fun i => by
                induction i with
                | zero => intro _; rfl
                | succ i ihi =>
                  intro y; rw [iterate_succ_apply', funext ihi, show b + (i + 1) = (b +
                    i) + 1 by omega,
                    ← hGeq a (b + i), ← hGeq a (b + i + 1)]; simp [mixedPartial,
                      iterate_succ_apply', partialY]
              have hty := taylor_bound_of_le (φ := fun s => D (a, b) (z.1, s)) ((hGmp a b ▸
                contDiff_mixedPartial_infty a b hGd).comp (contDiff_const.prodMk contDiff_id))
                (by linarith : 0 ≤ M) (k - b - 1)
                (fun s =>
                  by rw [hit, show b + (k - b - 1 + 1) = k by omega]; exact hM a hal k le_rfl (z.1,
                  s))
                (y₀ := tj j₀) (y := z.2) hyj.1.le
              simp_rw [hit, show k - b - 1 + 1 = k - b by omega] at hty
              exact hty.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith [hyj.1])
                (by linarith [hyj.2, htj j₀]) _).trans (pow_le_of_le_one hstp.le hstep_le1
                  (by omega))) (by linarith))
          exact (mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) hbd hp0.le) (hω0 z)).trans
            (le_add_of_nonneg_right hn2)
        · have hmc : z.2 ∈ collar n₀ := by
            by_cases hl : z.2 < tj j₀ + η
            · exact mem_iUnion₂.mpr ⟨j₀, Finset.mem_range.mpr (by omega),
                show 0 < |z.2 - tj j₀| ∧ _
                  by rw [abs_of_pos (by linarith [hyj.1])]; exact ⟨by linarith [hyj.1], by
                                            linarith⟩⟩
            · exact mem_iUnion₂.mpr ⟨j₀ + 1, Finset.mem_range.mpr (by omega),
                show 0 < |z.2 - tj (j₀ + 1)| ∧ _
                  by rw [abs_of_neg (by linarith [hyj.2])];                    exact ⟨by
                                            linarith [hyj.2],
                  by linarith [not_le.mp fun h => hplt ⟨not_lt.mp hl, h⟩]⟩⟩
          have hbd : |E₁ z| ≤ Mp := by
            dsimp only [E₁]; rw [hsum1]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (hχb j₀ z.2).1]
              exact (mul_le_of_le_one_right (abs_nonneg _) (hχb j₀ z.2).2).trans ((hPl hal hbl
                (Ioo_subset_Icc_self hyj)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
                (Nat.sub_le k b)) (by linarith)))
            · dsimp [trg]; split_ifs; · rw [Pi.zero_apply, abs_zero]; linarith
              · exact hM a hal b hbl z
          rw [indicator_of_mem hmc, mul_assoc]
          exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hω0 z))
            (mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) hbd hp0.le) (hω0 z))
      · have hz0 : E₁ z = 0 := by
          dsimp only [E₁, trg]; rw [sum_eq_zero fun j hj => by
            rw [hχo j z.2 fun hm => hy ⟨by
              have : (0 : ℝ) ≤ (j : ℝ) * step := mul_nonneg (Nat.cast_nonneg j) hstp.le; dsimp [tj]
                at hm; linarith [hm.1], by
              have hle := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Finset.mem_range.mp
                hj)) hstp.le
              dsimp [step] at hle; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hmp.ne')] at hle
              dsimp [tj] at hm; push_cast at hm hle; linarith [hm.2]⟩, mul_zero], zero_sub,
                neg_eq_zero]
          split_ifs; exacts [rfl, hDo a b z hy]
        simp only [hz0, abs_zero, zero_rpow hp0.ne', zero_mul]; exact add_nonneg (mul_nonneg
          (by positivity : 0 ≤ (M * step) ^ p) (hω0 z)) hn2
    have hE₂b : ∀ z, |E₂ z| ^ p * ω z ≤ K₂ * rexp (-z.1 ^ 2) *
        ∑ j ∈ range m, ∑ s ∈ Finset.Icc 1 b, |deriv^[s] (χ j) z.2| ^ p * σ z.2 := fun z => by
      have h1 := absSumRpoLe (range m) (fun j => ∑ s ∈ Finset.Icc 1 b, (b.choose s : ℝ) * P a (b -
        s) j z * deriv^[s] (χ j) z.2) hp0
      rw [card_range] at h1
      have h2 : ∀ j ∈ range m, |∑ s ∈ Finset.Icc 1 b, (b.choose s : ℝ) * P a (b - s) j z * deriv^[s]
        (χ j) z.2| ^ p ≤ ((k : ℝ) ^ p + 1) * Ccb ^ p *
            ∑ s ∈ Finset.Icc 1 b, |deriv^[s] (χ j) z.2| ^ p := fun j _ => by
        have hcd : ((Finset.Icc 1 b).card : ℝ) ^ p ≤ (k : ℝ) ^ p + 1 := by
          rw [Nat.card_Icc]; exact (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr
            (by omega : b + 1 - 1 ≤ k)) hp0.le).trans (le_add_of_nonneg_right zero_le_one)
        rw [mul_assoc]; refine (absSumRpoLe _ _ hp0).trans (mul_le_mul hcd ?_ (sum_nonneg fun _ _ =>
          by positivity) (by positivity))
        rw [mul_sum]; refine sum_le_sum fun s hs => ?_
        by_cases hy : z.2 ∈ Icc (tj j) (tj (j + 1))
        · rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]
          refine mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) ?_ hp0.le) (by positivity)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hsl : s ≤ k := (Finset.mem_Icc.mp hs).2.trans hbl
          have hch : b.choose s ≤ k.factorial := (Nat.choose_le_choose s hbl).trans (((mul_assoc
            (k.choose s) s.factorial (k - s).factorial ▸ Nat.choose_mul_factorial_mul_factorial
            hsl)) ▸ Nat.le_mul_of_pos_right _ (Nat.mul_pos s.factorial_pos (k - s).factorial_pos))
          dsimp only [Ccb]; rw [mul_assoc]; exact mul_le_mul (le_add_of_le_of_nonneg
            (Nat.cast_le.mpr hch) zero_le_one) ((hPl hal (by omega) hy).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k _)) (le_of_lt
            (by linarith : 0 < M)))) (abs_nonneg _) (by positivity)
        · simp [hχz j s z.2 hy, zero_rpow hp0.ne']
      refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum h2)
        (by positivity))) (hω0 z)).trans_eq ?_
      dsimp only [K₂, ω, productWeight]; simp_rw [mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have hci : Integrable (fun y => (collar n₀).indicator σ y) :=
      hσi.mono' (hσm.indicator (hcm n₀)).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [norm_eq_abs]; by_cases h : y ∈ collar n₀ <;> [simp [indicator_of_mem h, abs_of_pos (hσp
          y)]; simp [indicator_of_notMem h, (hσp y).le]])
    have hχi : ∀ j s, Integrable (fun y => |deriv^[s] (χ j) y| ^ p * σ y) := fun j s =>
      (hσi.const_mul (Kχ j s ^ p)).mono' ((((contDiff_iterate_deriv (hχc j)
      s).continuous.abs.rpow_const fun _ => Or.inr hp0.le).measurable.mul
          hσm).aestronglyMeasurable) (ae_of_all _ fun y => by
          rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hσp y).le)]
          exact mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) (hKχ j s y) hp0.le) (hσp
            y).le)
    have hsi : Integrable (fun y => ∑ j ∈ range m, ∑ s ∈ Finset.Icc 1 b, |deriv^[s] (χ j) y| ^ p * σ
      y) := integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun s _ => hχi j s
    have hi2 := (hgnt.const_mul (Mp ^ p)).mul_prod hci; have hi3 := (hgnt.const_mul K₂).mul_prod hsi
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (by positivity) (hω0 z))
      ((((hωi.const_mul ((M * step) ^ p)).add hi2).add hi3).const_mul ((2 : ℝ) ^ p)) (hE₁_ae.mono
        fun z h1 => ?_)).trans_lt ?_
    · dsimp only [Pi.sub_apply]; rw [show mixedPartial (a, b) H z - trg z = E₁ z + E₂ z by
        rw [hH_mp a b α.2 z]; dsimp [E₁, E₂]; ring]
      refine (mul_le_mul_of_nonneg_right (absRp hp0 _ _) (hω0 z)).trans ?_
      rw [mul_assoc, add_mul]; exact mul_le_mul_of_nonneg_left (add_le_add h1 (hE₂b z))
        (by positivity)
    · rw [integral_const_mul]; refine mul_lt_mul_of_pos_left ?_ (by positivity)
      have hi1 := hωi.const_mul ((M * step) ^ p)
      change (∫ z : ℝ × ℝ, ((M * step) ^ p * ω z + Mp ^ p * rexp (-z.1 ^ 2) * (collar n₀).indicator
        σ z.2) + K₂ * rexp (-z.1 ^ 2) * ∑ j ∈ range m, ∑ s ∈ Finset.Icc 1 b, |deriv^[s] (χ j) z.2| ^
        p * σ z.2) < _
      rw [integral_add (f := fun z => (M * step) ^ p * ω z + Mp ^ p * rexp (-z.1 ^ 2) * (collar
        n₀).indicator σ z.2) (hi1.add hi2) hi3, integral_add (f := fun z => (M * step) ^ p * ω z)
        hi1 hi2, integral_const_mul, show (∫ z : ℝ × ℝ, Mp ^ p * rexp (-z.1 ^ 2) * (collar
        n₀).indicator σ z.2) = Mp ^ p * (∫ x : ℝ, rexp (-x ^ 2)) * ∫ y, (collar n₀).indicator σ y
        from (integral_prod_mul (μ := volume) (ν := volume) (fun x => Mp ^ p * rexp (-x ^ 2))
        ((collar n₀).indicator σ)).trans (by rw [integral_const_mul]),
        show (∫ z : ℝ × ℝ, K₂ * rexp (-z.1 ^ 2) * ∑ j ∈ range m, ∑ s ∈ Finset.Icc 1 b, |deriv^[s] (χ
          j) z.2| ^ p * σ z.2) = K₂ * (∫ x : ℝ, rexp (-x ^ 2)) * ∫ y, ∑ j ∈ range m, ∑ s ∈
          Finset.Icc 1 b, |deriv^[s] (χ j) y| ^ p * σ y from (integral_prod_mul (μ := volume) (ν :=
          volume) (fun x => K₂ * rexp (-x ^ 2)) (fun y => ∑ j ∈ range m, ∑ s ∈ Finset.Icc 1
          b, |deriv^[s] (χ j) y| ^ p * σ y)).trans (by rw [integral_const_mul])]
      have hI2 : Mp ^ p * (∫ x : ℝ, rexp (-x ^ 2)) * ∫ y, (collar n₀).indicator σ y < τ :=
        (lt_div_iff₀' (by positivity)).mp (hn₀ n₀ le_rfl)
      have hI3 : K₂ * (∫ x : ℝ, rexp (-x ^ 2)) * ∫ y, ∑ j ∈ range m,
          ∑ s ∈ Finset.Icc 1 b, |deriv^[s] (χ j) y| ^ p * σ y ≤ τ := by
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun s _ => hχi j s]
        refine (mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ ((k : ℝ) * δcut) fun j _ =>
          ?_).trans_eq (by rw [card_range, nsmul_eq_mul])) (by positivity)).trans_eq ?_
        · rw [integral_finsetSum _ fun s _ => hχi j s]
          exact (sum_le_card_nsmul _ _ δcut fun s hs => (hχ_int j s (Finset.mem_Icc.mp hs).1
            ((Finset.mem_Icc.mp hs).2.trans hbl)).le).trans
            (by rw [nsmul_eq_mul, Nat.card_Icc]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
                  (by omega)) hδcut.le)
        · dsimp [δcut]; have := (Nat.cast_pos (α := ℝ).mpr hmp).ne'
          have := (Nat.cast_pos (α := ℝ).mpr hk).ne'; field_simp [hK₂_pos.ne', hIgp.ne']
      linarith
  have hsum_lt : ‖jetOfSmooth H hHc - ambR (jetOfSmooth f hf)‖ ^ p < ε ^ p := by
    rw [PiLp.norm_eq_sum (by rwa [htr]), htr, one_div,
      rpow_inv_rpow (sum_nonneg fun _ _ => by positivity) hp0.ne']
    exact (Finset.sum_lt_sum_of_nonempty ⟨⟨(0, 0), Nat.zero_le k⟩, Finset.mem_univ _⟩
      fun α _ => hcomp_lt α).trans_eq (by
        rw [sum_const, card_univ, nsmul_eq_mul]; dsimp [τ]; field_simp [hcard_pos.ne'])
  have h1 := rpow_lt_rpow (by positivity) hsum_lt (one_div_pos.mpr hp0)
  rwa [one_div, rpow_rpow_inv (norm_nonneg _) hp0.ne', rpow_rpow_inv hε.le hp0.ne', norm_sub_rev]
    at h1
/-- General all-order right-inverse theorem for degenerate product weights. -/
theorem productWeight_rightInverse_of_cutoffs {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y)
    (hσi : Integrable σ) {k : ℕ} (hk : 1 ≤ k) {p C : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] (hC : C ∈
    hardyAdmissibleConstants 2 p) (hcut : HasVanishingDerivativeCutoffs σ k p) : ‖partialXOperator
    (productWeight σ) hk (ofReal p)‖ = 1 ∧ ∃ R : weightedSobolevSpace (productWeight σ) (k - 1)
    (ofReal p) →L[ℝ] weightedSobolevSpace (productWeight σ) k (ofReal p), (partialXOperator
    (productWeight σ) hk (ofReal p)).comp R = .id ℝ _ ∧ ‖R‖ ≤ (1 + C ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htr : (ofReal p).toReal = p := toReal_ofReal hp0.le; let ω := productWeight σ
  have hωm : Measurable ω := (continuous_exp.comp ((continuous_fst.pow 2).neg)).measurable.mul
    (hσm.comp measurable_snd)
  have hωp : ∀ z, 0 < ω z := fun z => mul_pos (exp_pos _) (hσp z.2)
  have hω0 : ∀ z, 0 ≤ ω z := fun z => (hωp z).le
  have hgnt : Integrable (fun x : ℝ => rexp (-x ^ 2)) :=
    (integrable_expPowerWeight two_pos).congr (ae_of_all _ fun x => by
      rw [expPowerWeight, rpow_two, sq_abs])
  have hωi : Integrable ω := hgnt.mul_prod hσi; let S := planarHardyCLM hσm hσp hp hC
  have hS_norm : ∀ F, ‖S F‖ ≤ C * ‖F‖ := fun F => (S.le_opNorm F).trans (mul_le_mul_of_nonneg_right
    (by dsimp only [S, planarHardyCLM]; exact LinearMap.mkContinuous_norm_le _ hC.1 _)
      (norm_nonneg F))
  let rFun : SobolevJet ω (k - 1) (ofReal p) → SobolevJet ω k (ofReal p) := fun U => WithLp.toLp
    (ofReal p) fun α : MultiIndex k => if ha : (α.1.1 : ℕ) = 0 then if hb : (α.1.2 : ℕ) ≤ k - 1 then
    S (U.ofLp ⟨(⟨0, Nat.succ_pos _⟩, ⟨α.1.2, Nat.lt_succ_of_le hb⟩), by simp [hb]⟩)
        else 0
      else U.ofLp ⟨(⟨(α.1.1 : ℕ) - 1, by have := α.2; omega⟩,
          ⟨α.1.2, by have := α.2; omega⟩), by have := α.2; dsimp; omega⟩
  obtain ⟨ambR, hambR_ap, hambR_le⟩ : ∃ L : SobolevJet ω (k - 1) (ofReal p) →L[ℝ] SobolevJet ω k
    (ofReal p), (∀ U, L U = rFun U) ∧ ‖L‖ ≤ (1 + C ^ p) ^ (1 / p) := ⟨LinearMap.mkContinuous
      { toFun := rFun
        map_add' := fun U V => by
          apply PiLp.ext; intro α; change (rFun (U + V)).ofLp α = (rFun U).ofLp α + (rFun V).ofLp α
          dsimp only [rFun]; split_ifs; exacts [S.map_add _ _, (add_zero 0).symm, rfl]
        map_smul' := fun c U => by
          apply PiLp.ext; intro α; change (rFun (c • U)).ofLp α = c • (rFun U).ofLp α
          dsimp only [rFun]; split_ifs; exacts [S.map_smul c _, (smul_zero c).symm, rfl] }
      ((1 + C ^ p) ^ (1 / p))
      (fun U => by
        have hnp : ∀ {m : ℕ} (W : SobolevJet ω m (ofReal p)),
            ‖W‖ ^ p = ∑ β : MultiIndex m, ‖W.ofLp β‖ ^ p := fun W => by
          rw [PiLp.norm_eq_sum (by rw [htr]; exact hp0), htr, one_div,
            rpow_inv_rpow (sum_nonneg fun _ _ => rpow_nonneg (norm_nonneg _) p) hp0.ne']
        have htot : ‖rFun U‖ ^ p ≤ (1 + C ^ p) * ‖U‖ ^ p := by
          rw [hnp (rFun U), hnp U, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α :
            MultiIndex k => (α.1.1 : ℕ) = 0)]
          let mapB : Fin k → MultiIndex (k - 1) := fun b => ⟨(⟨0, Nat.succ_pos _⟩, ⟨b.1, by omega⟩),
            by simp; omega⟩
          have hinjB : Injective mapB := fun b₁ b₂ h => Fin.ext (congrArg (fun β : MultiIndex (k -
            1) => (β.1.2 : ℕ)) h)
          have h1 : ∑ α ∈ Finset.univ.filter (fun α : MultiIndex k => (α.1.1 : ℕ) = 0),
              ‖(rFun U).ofLp α‖ ^ p ≤ C ^ p * ∑ β : MultiIndex (k - 1), ‖U.ofLp β‖ ^ p := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun α : MultiIndex k =>
              (α.1.1 : ℕ) = 0)) (fun α : MultiIndex k => (α.1.2 : ℕ) ≤ k - 1)]
            have hz : ∑ α ∈ (Finset.univ.filter (fun α : MultiIndex k => (α.1.1 : ℕ) = 0)).filter
              (fun α : MultiIndex k => ¬(α.1.2 : ℕ) ≤ k - 1), ‖(rFun U).ofLp α‖ ^ p = 0 :=
              sum_eq_zero fun α hα => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
                dsimp only [rFun]; rw [dif_pos hα.1, dif_neg hα.2, norm_zero, zero_rpow hp0.ne']
            rw [hz, add_zero, Finset.filter_filter]
            refine (sum_le_sum (g := fun α : MultiIndex k => if h : (α.1.2 : ℕ) ≤ k - 1 then C ^ p *
              ‖U.ofLp ⟨(⟨0, Nat.succ_pos _⟩, ⟨α.1.2, by omega⟩), by simp; omega⟩‖ ^ p
              else 0) fun α hα => ?_).trans ?_
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
              dsimp only [rFun]; rw [dif_pos hα.2, dif_pos hα.1, dif_pos hα.2,
                ← mul_rpow hC.1 (norm_nonneg _)]
              exact rpow_le_rpow (norm_nonneg _) (hS_norm _) hp0.le
            · have hbij : ∑ α ∈ Finset.univ.filter (fun α : MultiIndex k => (α.1.1 : ℕ) = 0 ∧ (α.1.2
                : ℕ) ≤ k - 1), (if h : (α.1.2 : ℕ) ≤ k - 1 then C ^ p * ‖U.ofLp ⟨(⟨0, Nat.succ_pos
                _⟩, ⟨α.1.2, by omega⟩), by simp; omega⟩‖ ^ p
                  else 0) =
                  ∑ b : Fin k, C ^ p * ‖U.ofLp (mapB b)‖ ^ p :=
                Finset.sum_bij (fun α hα => ⟨α.1.2, by
                    simp only [Finset.mem_filter] at hα; omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun α₁ h₁ α₂ h₂ h => by
                    simp only [Finset.mem_filter] at h₁ h₂
                    have := congrArg Fin.val h
                    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;>
                      dsimp at this ⊢ <;> omega)
                  (fun b _ => ⟨⟨(⟨0, Nat.succ_pos k⟩, ⟨b.1, Nat.lt_succ_of_lt b.2⟩), show 0 + b.1 ≤
                    k by omega⟩,
                    by simp [Finset.mem_filter]; omega, by apply Fin.ext; rfl⟩)
                  (fun α hα => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
                    rw [dif_pos hα.2])
              have hsm := Finset.sum_le_univ_sum_of_nonneg (f := fun β : MultiIndex (k - 1) => C ^ p
                * ‖U.ofLp β‖ ^ p) (s := Finset.univ.map ⟨mapB, hinjB⟩) fun _ => mul_nonneg
                (rpow_nonneg hC.1 p) (rpow_nonneg (norm_nonneg _) p)
              rw [Finset.sum_map] at hsm; rw [hbij, mul_sum]; exact hsm
          have h2 : ∑ α ∈ Finset.univ.filter (fun α : MultiIndex k => ¬(α.1.1 : ℕ) = 0), ‖(rFun
            U).ofLp α‖ ^ p = ∑ β : MultiIndex (k - 1), ‖U.ofLp β‖ ^ p := (Finset.sum_bij (fun β _ =>
            shiftXIndex hk β) (fun _ _ => by simp [shiftXIndex])
              (fun _ _ _ _ h => shiftXIndex_injective hk h)
              (fun α hα => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
                refine ⟨⟨(⟨(α.1.1 : ℕ) - 1, by have := α.2; omega⟩,
                  ⟨α.1.2, by have := α.2; omega⟩), by have := α.2; dsimp; omega⟩,
                  Finset.mem_univ _, ?_⟩
                exact Subtype.ext (Prod.ext (Fin.ext (by simp [shiftXIndex]; omega)) (Fin.ext rfl)))
              (fun β _ => by
                have hne : ¬((shiftXIndex hk β).1.1 : ℕ) = 0 := by simp [shiftXIndex]
                dsimp only [rFun]; rw [dif_neg hne]
                exact congrArg (fun γ => ‖U.ofLp γ‖ ^ p) (by
                  apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [shiftXIndex]))).symm
          rw [h2]; linarith
        have hpow := rpow_le_rpow (rpow_nonneg (norm_nonneg _) p) htot (one_div_nonneg.mpr hp0.le)
        rwa [one_div, rpow_rpow_inv (norm_nonneg _) hp0.ne', mul_rpow (add_nonneg zero_le_one
          (rpow_nonneg hC.1 p)) (rpow_nonneg (norm_nonneg _) p), rpow_rpow_inv (norm_nonneg _)
          hp0.ne', ← one_div] at hpow),
      fun _ => rfl, LinearMap.mkContinuous_norm_le _ (by have := hC.1; positivity) _⟩
  have hamb_id : ∀ U, ambientPartialX ω hk (ofReal p) (ambR U) = U := fun U => by
    rw [hambR_ap]; apply PiLp.ext; intro β; change (rFun U).ofLp (shiftXIndex hk β) = U.ofLp β
    have hne : ¬((shiftXIndex hk β).1.1 : ℕ) = 0 := by simp [shiftXIndex]
    dsimp only [rFun]; rw [dif_neg hne]
    exact congrArg (fun γ => U.ofLp γ) (by
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [shiftXIndex])
  have hmaps_compact := proP5 hσm hσp hσi hk hp hC hcut ambR (fun U α => congrArg (fun W => W.ofLp
    α) (hambR_ap U))
  have hmaps : ∀ U ∈ weightedSobolevSpace ω (k - 1) (ofReal p),
      ambR U ∈ weightedSobolevSpace ω k (ofReal p) := fun U hU => by
    rw [mem_weightedSobolevSpace_iff, Metric.mem_closure_iff] at hU ⊢; intro ε hε
    let δ : ℝ := ε / (4 * (‖ambR‖ + 1))
    have hδ : 0 < δ := div_pos hε (by have := norm_nonneg ambR; positivity)
    obtain ⟨_, ⟨g, hg, rfl⟩, hUg⟩ := hU δ hδ
    obtain ⟨f, B, hf, hB1, hf_cd, hfo, hfg⟩ := dense_compact_smooth_in_core hωm hω0 hωi (k - 1) hp
      hg hδ
    have hRf := (mem_weightedSobolevSpace_iff _).mp (hmaps_compact f B hf hB1 hf_cd hfo)
    obtain ⟨W, hW, hWRf⟩ := Metric.mem_closure_iff.mp hRf (ε / 2) (half_pos hε); refine ⟨W, hW, ?_⟩
    rw [dist_eq_norm] at hUg hWRf ⊢; have h1 : ‖ambR U - ambR (jetOfSmooth f hf)‖ < ε / 2 := by
      have hms : ambR U - ambR (jetOfSmooth f hf) = ambR (U - jetOfSmooth f hf) := (ambR.map_sub U
        (jetOfSmooth f hf)).symm
      rw [hms]; have huf : ‖U - jetOfSmooth f hf‖ < 2 * δ := by
        have ht := norm_add_le (U - jetOfSmooth g hg) (jetOfSmooth g hg - jetOfSmooth f hf)
        rw [sub_add_sub_cancel, norm_sub_rev (jetOfSmooth g hg)] at ht; linarith
      have hAp : 0 < ‖ambR‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
      calc ‖ambR (U - jetOfSmooth f hf)‖ ≤ ‖ambR‖ * ‖U - jetOfSmooth f hf‖ := ambR.le_opNorm _
        _ < (‖ambR‖ + 1) * (2 * δ) := (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_left huf hAp)
        _ = ε / 2 := by dsimp only [δ]; field_simp [hAp.ne']; ring
    have ht := norm_add_le (ambR U - ambR (jetOfSmooth f hf)) (ambR (jetOfSmooth f hf) - W)
    have h2 : ‖ambR (jetOfSmooth f hf) - W‖ < ε / 2 := hWRf; rw [sub_add_sub_cancel] at ht; linarith
  let R : weightedSobolevSpace ω (k - 1) (ofReal p) →L[ℝ] weightedSobolevSpace ω k (ofReal p) :=
    (ambR.comp (weightedSobolevSpace ω (k - 1) (ofReal p)).subtypeL).codRestrict
    (weightedSobolevSpace ω k (ofReal p)) (fun u => hmaps u.1 u.2)
  have hTR : (partialXOperator ω hk (ofReal p)).comp R = .id ℝ _ := by
    exact ContinuousLinearMap.ext fun u => Subtype.ext (hamb_id u.1)
  have hR_le : ‖R‖ ≤ (1 + C ^ p) ^ (1 / p) := ContinuousLinearMap.opNorm_le_bound _
    (by have := hC.1; positivity) fun u =>
      (ambR.le_opNorm u.1).trans (mul_le_mul_of_nonneg_right hambR_le (norm_nonneg u))
  have hTq : ‖partialXOperator ω hk (ofReal p)‖ = 1 := by
    let T := partialXOperator ω hk (ofReal p)
    refine le_antisymm (norm_partialXOperator_le_one ω hk _) (le_of_forall_pos_le_add fun δ hδ =>
      ?_)
    by_cases hδ1 : 1 ≤ δ
    · linarith [norm_nonneg T]
    let r : ℝ := (1 - δ) ^ p; have hr1 : r < 1 := rpow_lt_one (by linarith) (by linarith) hp0
    obtain ⟨t, ht⟩ := exists_nat_gt ((r / (1 - r)) ^ (1 / p))
    have ht0 : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt (rpow_nonneg (div_nonneg (rpow_nonneg
      (by linarith) p) (by linarith)) _) ht
    obtain ⟨_, hIp, _, _, hvk, hnk⟩ := expLinJet hσm hσp hσi k hp ht0.le
    obtain ⟨_, _, _, _, hvk1, hnk1⟩ := expLinJet hσm hσp hσi (k - 1) hp ht0.le
    let u : weightedSobolevSpace ω k (ofReal p) := ⟨jetOfSmooth _ hvk, jetOfSmooth_mem _ hvk⟩
    have hdx : partialX (fun z : ℝ × ℝ => rexp ((t : ℝ) * z.1)) =
        (t : ℝ) • fun z : ℝ × ℝ => rexp ((t : ℝ) * z.1) := by
      ext z; exact ((((hasDerivAt_id z.1).const_mul (t : ℝ)).exp).deriv).trans
        (by simp [id_eq, mul_comm])
    obtain ⟨hpx, hTu⟩ := partialXOperator_extends ω hk _ _ hvk u rfl
    have hTup : ‖T u‖ ^ p = (∑ a ∈ range k, ((t : ℝ) ^ (a + 1)) ^ p) * (rexp ((p * (t : ℝ) / 2) ^ 2)
      * (∫ x : ℝ, rexp (-x ^ 2)) * ∫ y, σ y) := by
      change ‖(T u).1‖ ^ p = _; rw [hTu, show jetOfSmooth _ hpx = (t :
        ℝ) • jetOfSmooth _ hvk1 from by
        rw [← jetOfSmooth_smul]; refine PiLp.ext fun α => ?_
        dsimp only [jetOfSmooth, WithLp.ofLp_toLp]; generalize_proofs m1 m2
        exact Lp.ext_iff.mpr ((MemLp.coeFn_toLp m1).trans ((EventuallyEq.of_eq (by rw [hdx])).trans
          (MemLp.coeFn_toLp m2).symm)),
        norm_smul, norm_eq_abs, abs_of_pos ht0, mul_rpow ht0.le (norm_nonneg _), hnk1,
        ← mul_assoc, mul_sum, show k - 1 + 1 = k by omega]
      congr 1; exact sum_congr rfl fun a _ => by
        rw [pow_succ', mul_rpow ht0.le (pow_nonneg ht0.le a)]
    let S0 : ℝ := ∑ a ∈ range k, ((t : ℝ) ^ (a + 1)) ^ p
    have hnk' : ‖u‖ ^ p = (1 + S0) * (rexp ((p * (t : ℝ) / 2) ^ 2) * (∫ x : ℝ, rexp (-x ^ 2)) * ∫ y,
      σ y) := by change ‖jetOfSmooth _ hvk‖ ^ p = _; rw [hnk, sum_range_succ']; simp [S0, add_comm]
    have hr0 : 0 ≤ r := rpow_nonneg (by linarith) p
    have htp : r < (t : ℝ) ^ p * (1 - r) := (div_lt_iff₀ (sub_pos.mpr hr1)).mp
      (by simpa only [one_div, rpow_inv_rpow (div_nonneg hr0 (sub_pos.mpr hr1).le) hp0.ne'] using
            rpow_lt_rpow (by positivity) ht hp0)
    have hSg : (t : ℝ) ^ p ≤ S0 := by
      simpa using single_le_sum (f := fun a : ℕ => ((t : ℝ) ^ (a + 1)) ^ p) (fun _ _ =>
        by positivity) (Finset.mem_range.mpr hk)
    have hrt : r * (1 + S0) < S0 :=
      by linarith [htp, mul_le_mul_of_nonneg_right hSg (sub_pos.mpr hr1).le]
    have hop := rpow_le_rpow (norm_nonneg _) (T.le_opNorm u) hp0.le
    rw [mul_rpow (norm_nonneg T) (norm_nonneg u), hTup, hnk', ← mul_assoc (‖T‖ ^ p)] at hop
    have hlt : r < ‖T‖ ^ p := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right
      ((mul_lt_mul_of_pos_right hrt hIp).trans_le hop) hIp.le) (add_nonneg zero_le_one (sum_nonneg
      fun _ _ => by positivity))
    have h1 := rpow_lt_rpow hr0 hlt (one_div_pos.mpr hp0)
    rw [one_div, rpow_rpow_inv (by linarith) hp0.ne', rpow_rpow_inv (norm_nonneg T) hp0.ne'] at h1
    linarith
  exact ⟨hTq, R, hTR, hR_le⟩
/-- Smooth-core membership of the four generators `x`, `exp x`, `y`, `exp y`. -/
lemma generators_inSmoothSobolevCore_productWeight {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 <
    σ y) (hσi : Integrable σ) (k : ℕ) {p : ℝ} (hp : 1 ≤ p) (hyt : Integrable (fun y => |y| ^ p * σ
    y)) (het : Integrable (fun y => |rexp y| ^ p * σ y)) : InSmoothSobolevCore (productWeight σ) k
    (ofReal p) (fun z => z.1) ∧ InSmoothSobolevCore (productWeight σ) k (ofReal p) (fun z => rexp
    z.1) ∧ InSmoothSobolevCore (productWeight σ) k (ofReal p) (fun z => z.2) ∧
      InSmoothSobolevCore (productWeight σ) k (ofReal p) (fun z => rexp z.2) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hgw : ∀ x : ℝ, expPowerWeight 2 x = rexp (-x ^ 2) := fun x => by
    rw [expPowerWeight, rpow_two, sq_abs]
  have hg0 : Integrable (fun x : ℝ => rexp (-x ^ 2)) := (integrable_expPowerWeight two_pos).congr
    (ae_of_all _ hgw)
  obtain ⟨hgx, hgex⟩ := (integrable_exp_expPowerWeight_iff two_pos hp).mpr one_lt_two
  simp_rw [hgw] at hgx hgex
  have hmem : ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) v → (∀ α : MultiIndex k, Integrable (fun z
    => |mixedPartial (α.1.1, α.1.2) v z| ^ p * productWeight σ z)) → InSmoothSobolevCore
    (productWeight σ) k (ofReal p) v := fun hv hi => ⟨hv.of_le (WithTop.coe_le_coe.mpr le_top), fun
    α => (memLp_productWeight_iff hσm hσp hp (contDiff_mixedPartial_infty _ _
    hv).continuous.aestronglyMeasurable).mpr (hi α)⟩
  have hzero_it : ∀ c, deriv^[c] (0 : ℝ → ℝ) = 0 := fun c => by
    induction c with
    | zero => rfl
    | succ c ih => rw [iterate_succ_apply', ih]; ext t; exact deriv_const t 0
  have hexp_it : ∀ c, deriv^[c] rexp = rexp := fun c => by
    induction c with
    | zero => rfl
    | succ c ih => rw [iterate_succ_apply', ih, Real.deriv_exp]
  have h1t : ∀ c t, deriv^[c] (fun _ : ℝ => (1 : ℝ)) t = if c = 0 then 1 else 0 := fun c t => by
    rcases c with _ | c
    · simp
    · rw [if_neg (Nat.succ_ne_zero c), iterate_succ_apply, show deriv (fun _ : ℝ => (1 :
        ℝ)) = 0 from funext fun _ => deriv_const _ 1, hzero_it]; rfl
  have hid_it : ∀ c t, deriv^[c] (fun s : ℝ => s) t =
      if c = 0 then t else if c = 1 then 1 else 0 := fun c t => by
    rcases c with _ | _ | c
    · simp
    · simp
    · rw [if_neg (by omega), if_neg (by omega), iterate_succ_apply,
        deriv_id'', h1t,
        if_neg (Nat.succ_ne_zero c)]
  have hpdi : ∀ {f₁ f₂ : ℝ → ℝ}, Integrable (fun x => |f₁ x| ^ p * rexp (-x ^ 2)) → Integrable (fun
    y => |f₂ y| ^ p * σ y) → Integrable (fun z : ℝ × ℝ => |f₁ z.1 * f₂ z.2| ^ p * productWeight σ z)
    :=
    fun h1 h2 => (h1.mul_prod h2).congr (ae_of_all _ fun z => by
      dsimp only [productWeight]; rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]; ring)
  have h1g : Integrable (fun x => |(1 : ℝ)| ^ p * rexp (-x ^ 2)) := by simpa using hg0
  have h1σ : Integrable (fun y => |(1 : ℝ)| ^ p * σ y) := by simpa using hσi
  refine ⟨hmem contDiff_fst fun α => ?_, hmem contDiff_fst.exp fun α => ?_, hmem contDiff_snd fun α
    => ?_, hmem contDiff_snd.exp fun α => ?_⟩
  · rw [show mixedPartial (α.1.1, α.1.2) (fun z : ℝ × ℝ => z.1) = fun z => deriv^[α.1.1] (fun s =>
      s) z.1 * deriv^[α.1.2] (fun _ => (1 : ℝ)) z.2 from
      funext fun z => by have h := congrFun (mixedPartial_tensor α.1.1 α.1.2
        (fun s : ℝ => s) (fun _ => (1 : ℝ))) z; simpa using h]
    refine hpdi ?_ ?_
    · simp_rw [hid_it]; split_ifs; exacts [hgx, h1g, by simp [zero_rpow hp0.ne']]
    · simp_rw [h1t]; split_ifs; exacts [h1σ, by simp [zero_rpow hp0.ne']]
  · rw [show mixedPartial (α.1.1, α.1.2) (fun z : ℝ × ℝ => rexp
      z.1) = fun z => rexp z.1 * deriv^[α.1.2] (fun _ => (1 : ℝ)) z.2 from
      funext fun z => by
        simpa [hexp_it] using congrFun (mixedPartial_tensor α.1.1 α.1.2 Real.exp (fun _ => (1 : ℝ)))
          z]
    refine hpdi hgex ?_; simp_rw [h1t]; split_ifs; exacts [h1σ, by simp [zero_rpow hp0.ne']]
  · rw [show mixedPartial (α.1.1, α.1.2) (fun z : ℝ × ℝ => z.2) = fun z => deriv^[α.1.1] (fun _ =>
      (1 : ℝ)) z.1 * deriv^[α.1.2] (fun s => s) z.2 from
      funext fun z => by have h := congrFun (mixedPartial_tensor α.1.1 α.1.2
        (fun _ => (1 : ℝ)) (fun s : ℝ => s)) z; simpa using h]
    refine hpdi ?_ ?_
    · simp_rw [h1t]; split_ifs; exacts [h1g, by simp [zero_rpow hp0.ne']]
    · simp_rw [hid_it]; split_ifs; exacts [hyt, h1σ, by simp [zero_rpow hp0.ne']]
  · rw [show mixedPartial (α.1.1, α.1.2) (fun z : ℝ × ℝ => rexp z.2) = fun z => deriv^[α.1.1] (fun _
      => (1 : ℝ)) z.1 * rexp z.2 from
      funext fun z => by
        simpa [hexp_it] using congrFun (mixedPartial_tensor α.1.1 α.1.2 (fun _ => (1 : ℝ)) rexp) z]
    refine hpdi ?_ het; simp_rw [h1t]; split_ifs; exacts [h1g, by simp [zero_rpow hp0.ne']]
/-- All-order affirmative resolution (every `k ≥ 1`, every real `1 ≤ p < ∞`, `q = p`). -/
theorem admissibleWeightedSobolev_spikeProductWeight {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ofReal p)] : AdmissibleWeightedSobolev (spikeProductWeight ((k : ℝ) * p)) k (ofReal
    p) (ofReal p) ∧ ‖partialXOperator (spikeProductWeight ((k : ℝ) * p)) hk (ofReal p)‖ = 1 ∧ ∃ R :
    weightedSobolevSpace (spikeProductWeight ((k : ℝ) * p)) (k - 1) (ofReal p) →L[ℝ]
    weightedSobolevSpace (spikeProductWeight ((k : ℝ) * p)) k (ofReal p), (partialXOperator
    (spikeProductWeight ((k : ℝ) * p)) hk (ofReal p)).comp R = .id ℝ _ ∧
        ‖R‖ ≤ (1 + (p ^ (1 / (2 : ℝ)) * (√π / 2)) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp; let s : ℝ := (k : ℝ) * p
  obtain ⟨hgy, hgey⟩ := (integrable_exp_expPowerWeight_iff two_pos hp).mpr one_lt_two
  have hle_g : ∀ y, spikeFactor s y ≤ expPowerWeight 2 y := fun y => by
    rw [expPowerWeight, rpow_two, sq_abs]; exact spikeFactor_le_exp s y
  have hy_i : Integrable (fun y => |y| ^ p * spikeFactor s y) := hgy.mono'
    (((continuous_abs.rpow_const fun _ => Or.inr hp0.le).measurable).mul
      (measurable_spikeFactor s)).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg y) p) (spikeFactor_pos s
          y).le)]
        exact mul_le_mul_of_nonneg_left (hle_g y) (rpow_nonneg (abs_nonneg y) p))
  have hey_i : Integrable (fun y => |rexp y| ^ p * spikeFactor s y) := hgey.mono'
    (((continuous_exp.abs.rpow_const fun _ => Or.inr hp0.le).measurable).mul
      (measurable_spikeFactor s)).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _) p) (spikeFactor_pos s
          y).le)]
        exact mul_le_mul_of_nonneg_left (hle_g y) (rpow_nonneg (abs_nonneg _) p))
  obtain ⟨hx, hex, hy, hey⟩ := generators_inSmoothSobolevCore_productWeight (measurable_spikeFactor
    s) (spikeFactor_pos s) (integrable_spikeFactor s) k hp hy_i hey_i
  have hC : p ^ (1 / (2 : ℝ)) * (√π / 2) ∈ hardyAdmissibleConstants 2 p := by
    have h := hardy_expPower_lp_mem one_le_two hp; have hg : Gamma (1 + 1 / (2 : ℝ)) = √π / 2 := by
      rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Gamma_add_one (by norm_num),
        Gamma_one_half_eq]; ring
    rwa [hg] at h
  obtain ⟨hT1, R, hTR, hRn⟩ := productWeight_rightInverse_of_cutoffs (measurable_spikeFactor s)
    (spikeFactor_pos s) (integrable_spikeFactor s) hk hp hC
    (hasVanishingDerivativeCutoffs_spikeFactor hk hp)
  exact ⟨⟨hx, hex, hy, hey, partialXOperator (spikeProductWeight s) hk (ofReal p),
    partialXOperator_extends _ hk _, fun w => ⟨R w, congrArg (fun L => L w) hTR⟩⟩, hT1, R, hTR, hRn⟩
private lemma gausL2Cs {σ : ℝ → ℝ} (hσ_m : Measurable σ) (hσp : ∀ y, 0 < σ y) (hω : Integrable
    (productWeight σ)) {w : ℝ × ℝ → ℝ} (hwc : Continuous w) (hw2 : Integrable (fun z => w z ^ 2 *
    productWeight σ z)) : Integrable (fun z => |w z| * productWeight σ z) ∧ ∫ z, |w z| *
    productWeight σ z ≤ (∫ z, w z ^ 2 * productWeight σ z) ^ (1 / (2 : ℝ)) *
          (∫ z, productWeight σ z) ^ (1 / (2 : ℝ)) := by
  have hnn : ∀ z, 0 ≤ productWeight σ z := fun z => mul_nonneg (exp_pos _).le (hσp z.2).le
  have hwm : Measurable (productWeight σ) := ((continuous_exp.comp ((continuous_fst.pow
    2).neg)).measurable).mul (hσ_m.comp measurable_snd)
  have h2m : ∀ {f : ℝ × ℝ → ℝ}, AEStronglyMeasurable f → Integrable (fun z => f z ^ 2) →
      MemLp f 2 volume := fun {f} hf hi => by
    change eLpNorm f 2 volume < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
      ENNReal.toReal_ofNat]
    refine rpow_lt_top_of_nonneg (by positivity) ?_
    rw [lintegral_congr_ae (ae_of_all _ fun z => show ‖f z‖ₑ ^ (2 : ℝ) = ‖f z ^ 2‖ₑ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq, sq, enorm_mul])]
    exact hi.2.ne
  have h2eq : ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hm1 : MemLp (fun z => w z * √(productWeight σ z)) (ofReal 2) volume := h2eq.symm ▸ h2m
    (hwc.measurable.mul hwm.sqrt).aestronglyMeasurable (hw2.congr (ae_of_all _ fun z =>
    by dsimp only; rw [mul_pow, sq_sqrt (hnn z)]))
  have hm2 : MemLp (fun z => √(productWeight σ z)) (ofReal 2) volume := h2eq.symm ▸ h2m
    hwm.sqrt.aestronglyMeasurable (hω.congr (ae_of_all _ fun z =>
    by dsimp only; rw [sq_sqrt (hnn z)]))
  have hb := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hm1 hm2
  have hmul : ∀ z, ‖w z * √(productWeight σ z)‖ * ‖√(productWeight σ z)‖ =
      |w z| * productWeight σ z := fun z => by
    rw [norm_eq_abs, norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_assoc, ← sq,
      sq_sqrt (hnn z)]
  have hsq : ∀ z, √(productWeight σ z) ^ (2 : ℝ) = productWeight σ z := fun z => by
    rw [rpow_two, sq_sqrt (hnn z)]
  simp_rw [hmul, norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_rpow (abs_nonneg
    _) (sqrt_nonneg _), hsq, rpow_two, sq_abs] at hb
  exact ⟨((h2eq ▸ hm2 : MemLp _ 2 volume).integrable_mul (h2eq ▸ hm1)).norm.congr (ae_of_all _ fun z
    => by dsimp; rw [abs_mul, mul_comm, ← norm_eq_abs, ← norm_eq_abs]; exact hmul z), hb⟩
private lemma gaussian_l2_stein_bound {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) (hσi :
    Integrable σ) {v : ℝ × ℝ → ℝ} (hvd : ContDiff ℝ 1 v) (hv2 : Integrable (fun z => v z ^ 2 *
    productWeight σ z)) (hvx2 : Integrable (fun z => partialX v z ^ 2 * productWeight σ z)) : (1 / 2
    : ℝ) * (∫ z, productWeight σ z) ≤ (∫ z, v z ^ 2 * productWeight σ z) + (∫ z, (partialX v z - 1)
    ^ 2 * productWeight σ z) ^ (1 / (2 : ℝ)) * (∫ z, productWeight σ z) ^ (1 / (2 : ℝ)) := by
  let e : ℝ → ℝ := fun x => rexp (-x ^ 2)
  have hec : Continuous e := continuous_exp.comp ((continuous_id.pow 2).neg)
  have hew : ∀ x, expPowerWeight 2 x = e x := fun x => by simp [expPowerWeight, e, sq_abs]
  have he0 : Integrable e := (integrable_expPowerWeight two_pos).congr (ae_of_all _ hew)
  have he2 : Integrable (fun x => x ^ 2 * e x) := (integrable_rpow_mul_expPowerWeight two_pos
    2).congr (ae_of_all _ fun x => by dsimp; rw [sq_abs, hew])
  have hede : ∀ x, HasDerivAt e (-2 * x * e x) x := fun x => (((hasDerivAt_pow 2
    x).neg).exp).congr_deriv (by dsimp [Pi.neg_apply]; ring)
  have he2_eq : ∫ x, x ^ 2 * e x = (1 / 2 : ℝ) * ∫ x, e x := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hasDerivAt_id x) (fun x _ =>
      hede x) ((he2.const_mul (-2)).congr (ae_of_all _ fun x => by dsimp [Pi.mul_apply]; ring))
      (he0.congr (ae_of_all _ fun x => by simp [Pi.mul_apply]))
      ((he0.add he2).mono' (continuous_id.mul hec).aestronglyMeasurable (ae_of_all _ fun x => by
        dsimp [Pi.mul_apply, Pi.add_apply]; rw [abs_mul, abs_of_pos (exp_pos _)]
        nlinarith only [sq_nonneg (|x| - 1), sq_abs x, exp_pos (-x ^ 2)]))
    have hl : (∫ x, x * (-2 * x * e x)) = -2 * ∫ x, x ^ 2 * e x := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have hr : -∫ x, (1 : ℝ) * e x = -∫ x, e x := by simp
    dsimp only [id] at h; linarith
  have hω : Integrable (productWeight σ) := he0.mul_prod hσi
  have hpx_c : Continuous (partialX v) := (show partialX v = fun z => (fderiv ℝ v z) (1, 0) from
    funext fun z => partialX_eq_fderiv (hvd.differentiable one_ne_zero) z) ▸ (hvd.continuous_fderiv
    one_ne_zero).clm_apply continuous_const
  have hsu : Integrable (fun z => (partialX v z - 1) ^ 2 * productWeight σ z) := ((hvx2.add
    hω).const_mul 2).mono' ((((hpx_c.sub continuous_const).pow 2).measurable.mul
    ((hec.measurable.comp measurable_fst).mul (hσm.comp measurable_snd))).aestronglyMeasurable)
      (ae_of_all _ fun z => by
        have hp : 0 ≤ productWeight σ z := mul_nonneg (exp_pos _).le (hσp z.2).le
        rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
        have : (partialX v z - 1) ^ 2 ≤ 2 * (partialX v z ^ 2 + 1) :=
          by nlinarith only [sq_nonneg (partialX v z + 1)]
        calc (partialX v z - 1) ^ 2 * productWeight σ z ≤ 2 * (partialX v z ^ 2 + 1) * productWeight
              σ z :=
              mul_le_mul_of_nonneg_right this hp
          _ = 2 * (partialX v z ^ 2 * productWeight σ z + productWeight σ z) := by ring)
  obtain ⟨hsub1, hcs⟩ := gausL2Cs hσm hσp hω (hpx_c.sub continuous_const) hsu
  have hslice : ∀ᵐ y, (1 / 2 : ℝ) * (∫ x, productWeight σ (x, y)) ≤ (∫ x, v (x, y) ^ 2 *
    productWeight σ (x, y)) + ∫ x, |partialX v (x, y) - 1| * productWeight σ (x, y) := by
    filter_upwards [hv2.prod_left_ae, hvx2.prod_left_ae] with y hvy hvxy
    have hg2 : Integrable (fun x => v (x, y) ^ 2 * e x) :=
      (hvy.mul_const (σ y)⁻¹).congr (ae_of_all _ fun x => by
        dsimp [productWeight, e]; field_simp [(hσp y).ne'])
    have hg'2 : Integrable (fun x => partialX v (x, y) ^ 2 * e x) :=
      (hvxy.mul_const (σ y)⁻¹).congr (ae_of_all _ fun x => by
        dsimp [productWeight, e]; field_simp [(hσp y).ne'])
    have hdom : ∀ {a b : ℝ → ℝ}, Continuous a → Continuous b → Integrable (fun x => a x ^ 2 * e x) →
      Integrable (fun x => b x ^ 2 * e x) → Integrable (fun x => a x * b x * e x) := fun {a b} ha hb
      hia hib =>
      (hia.add hib).mono' ((ha.mul hb).mul hec).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
        have : |a x| * |b x| ≤ a x ^ 2 + b x ^ 2 := by
          nlinarith only [sq_nonneg (|a x| - |b x|), sq_abs (a x), sq_abs (b x)]
        calc |a x| * |b x| * e x ≤ (a x ^ 2 + b x ^ 2) * e x :=
              mul_le_mul_of_nonneg_right this (exp_pos _).le
          _ = a x ^ 2 * e x + b x ^ 2 * e x := add_mul _ _ _)
    have hvc : Continuous (fun x => v (x, y)) := hvd.continuous.comp (continuous_id.prodMk
      continuous_const)
    have hvxc : Continuous (fun x => partialX v (x, y)) := hpx_c.comp (continuous_id.prodMk
      continuous_const)
    have he1 : Integrable (fun x => (1 : ℝ) ^ 2 * e x) := by simpa using he0
    have hg'i : Integrable (fun x => partialX v (x, y) * e x) := (hdom hvxc continuous_const hg'2
      he1).congr (ae_of_all _ fun x => by dsimp; ring)
    have hxgi : Integrable (fun x => 2 * x * v (x, y) * e x) := ((hdom hvc continuous_id hg2
      he2).const_mul 2).congr (ae_of_all _ fun x => by dsimp; ring)
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => (((hvd.comp
      (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable one_ne_zero x).hasDerivAt))
      (fun x _ => hede x) (hxgi.neg.congr (ae_of_all _ fun x => by dsimp [Pi.mul_apply]; ring))
      (hg'i.congr (ae_of_all _ fun x => rfl))
      ((hdom hvc continuous_const hg2 he1).congr (ae_of_all _ fun x =>
        by dsimp [Pi.mul_apply]; ring))
    have h1 : ∫ x, v (x, y) * (-2 * x * e x) = -∫ x, 2 * x * v (x, y) * e x := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have h2 : ∫ x, 2 * x * v (x, y) * e x ≤ (∫ x, x ^ 2 * e x) + ∫ x, v (x, y) ^ 2 * e x := by
      rw [← integral_add he2 hg2]; exact integral_mono hxgi (he2.add hg2) fun x => by
        dsimp; nlinarith only [sq_nonneg (x - v (x, y)), exp_pos (-x ^ 2)]
    have h3 : (∫ x, e x) - ∫ x, partialX v (x, y) * e x ≤ ∫ x, |partialX v (x, y) - 1| * e x := by
      rw [← integral_sub he0 hg'i]
      exact integral_mono (he0.sub hg'i) ((hg'i.sub he0).norm.congr (ae_of_all _ fun x => by
        dsimp; rw [← sub_one_mul, abs_mul, abs_of_pos (exp_pos _)])) fun x => by
        dsimp; rw [← one_sub_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le
    simpa only [productWeight, e, add_mul, mul_assoc, ← integral_mul_const] using
      mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) * ∫ x, e x ≤
        (∫ x, v (x, y) ^ 2 * e x) + ∫ x, |partialX v (x, y) - 1| * e x by
        have hibp' : ∫ x, v (x, y) * (-2 * x * e x) = -∫ x, partialX v (x, y) * e x := hibp
        linarith [he2_eq, hibp', h1, h2, h3]) (hσp y).le
  have hy := integral_mono_ae (hω.integral_prod_right.const_mul (1 / 2))
    (hv2.integral_prod_right.add hsub1.integral_prod_right) hslice
  have hsub1' : Integrable (fun z => |partialX v z - 1| * productWeight σ z) := hsub1
  change (∫ y, (1 / 2 : ℝ) * ∫ x, productWeight σ (x, y)) ≤ ∫ y, ((∫ x, v (x, y) ^ 2 * productWeight
    σ (x, y)) + ∫ x, |partialX v (x, y) - 1| * productWeight σ (x, y)) at hy
  rw [integral_const_mul, integral_add hv2.integral_prod_right hsub1'.integral_prod_right,
    ← integral_prod_symm _ hω, ← integral_prod_symm _ hv2, ← integral_prod_symm _ hsub1'] at hy
  exact hy.trans (add_le_add_right hcs _)
private lemma l2_P7 {σ : ℝ → ℝ} (hσ_m : Measurable σ) (hσp : ∀ y, 0 < σ y) (hσi : Integrable σ) {K :
    ℝ} (hK0 : 0 ≤ K) (hseq : ∀ δ > (0 : ℝ), ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ 1 v ∧ Integrable (fun z => v
    z ^ 2 * productWeight σ z) ∧ Integrable (fun z => partialX v z ^ 2 * productWeight σ z) ∧ (∫ z,
    v z ^ 2 * productWeight σ z) + ∫ z, partialX v z ^ 2 * productWeight σ z ≤ (K + δ) ^ 2 * ∫ z,
    productWeight σ z ∧ (∫ z, (partialX v z - 1) ^ 2 * productWeight σ z) ^ (1 / (2 : ℝ)) ≤ δ) :
    √(3 / 2) ≤ K := by
  have he : Integrable (fun x : ℝ => rexp (-x ^ 2)) := (integrable_expPowerWeight two_pos).congr
    (ae_of_all _ fun x => by simp [expPowerWeight, sq_abs])
  have hω : Integrable (productWeight σ) := he.mul_prod hσi
  have hI : 0 < ∫ z, productWeight σ z := integral_pos_of_pos₂ (fun z => mul_pos (exp_pos _) (hσp
    z.2)) hω
  rw [← sqrt_sq hK0]; refine sqrt_le_sqrt (le_of_forall_pos_le_add fun ε hε => ?_)
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlm : Tendsto (fun n : ℕ => (K + 1 / ((n : ℝ) + 1)) ^ 2 + 3 * (1 / ((n : ℝ) + 1)) * (∫ z,
    productWeight σ z) ^ (-(1 / (2 : ℝ)))) atTop (nhds (K ^ 2)) := by
    simpa using ((h0.const_add K).pow 2).add ((h0.const_mul 3).mul_const _)
  obtain ⟨n, hn⟩ := (hlm.eventually (gt_mem_nhds (lt_add_of_pos_right (K ^ 2) hε))).exists
  let δ : ℝ := 1 / ((n : ℝ) + 1); obtain ⟨v, hvd, hv2, hvx2, htot, herr⟩ := hseq δ (by positivity)
  have hst := gaussian_l2_stein_bound hσ_m hσp hσi hvd hv2 hvx2
  have hpx_c : Continuous (partialX v) := (show partialX v = fun z => (fderiv ℝ v z) (1, 0) from
    funext fun z => partialX_eq_fderiv (hvd.differentiable one_ne_zero) z) ▸ (hvd.continuous_fderiv
    one_ne_zero).clm_apply continuous_const
  have hsu : Integrable (fun z => (partialX v z - 1) ^ 2 * productWeight σ z) := ((hvx2.add
    hω).const_mul 2).mono' ((((hpx_c.sub continuous_const).pow 2).measurable.mul
    (((continuous_exp.comp ((continuous_fst.pow 2).neg)).measurable).mul
        (hσ_m.comp measurable_snd))).aestronglyMeasurable) (ae_of_all _ fun z => by
      have hp : 0 ≤ productWeight σ z := mul_nonneg (exp_pos _).le (hσp z.2).le
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
      have : (partialX v z - 1) ^ 2 ≤ 2 * (partialX v z ^ 2 + 1) :=
        by nlinarith only [sq_nonneg (partialX v z + 1)]
      calc (partialX v z - 1) ^ 2 * productWeight σ z ≤ 2 * (partialX v z ^ 2 + 1) * productWeight σ
            z :=
            mul_le_mul_of_nonneg_right this hp
        _ = 2 * (partialX v z ^ 2 * productWeight σ z + productWeight σ z) := by ring)
  obtain ⟨hsub1, hcs⟩ := gausL2Cs hσ_m hσp hω (hpx_c.sub continuous_const) hsu
  have h1 : (∫ z, productWeight σ z) - ∫ z, partialX v z ^ 2 * productWeight σ z ≤
      2 * ∫ z, |partialX v z - 1| * productWeight σ z := by
    rw [← integral_sub hω hvx2, ← integral_const_mul]
    exact integral_mono (hω.sub hvx2) (hsub1.const_mul 2) fun z => by
      dsimp; rw [abs_sub_comm]; have := le_abs_self (1 - partialX v z)
      rw [← one_sub_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [this, sq_nonneg (partialX v z - 1)])
        (mul_nonneg (exp_pos _).le (hσp z.2).le)
  have hb := mul_le_mul_of_nonneg_right herr (rpow_nonneg hI.le (1 / 2))
  have hdiv := mul_le_mul_of_nonneg_right (show (3 / 2 : ℝ) * ∫ z, productWeight σ z ≤
    (K + δ) ^ 2 * (∫ z, productWeight σ z) + 3 * δ * (∫ z, productWeight σ z) ^ (1 / (2 : ℝ)) by
    have hcs' : ∫ z, |partialX v z - 1| * productWeight σ z ≤ (∫ z, (partialX v z - 1) ^ 2 *
      productWeight σ z) ^ (1 / (2 : ℝ)) * (∫ z, productWeight σ z) ^ (1 / (2 : ℝ)) := hcs
    have hb' : (∫ z, (partialX v z - 1) ^ 2 * productWeight σ z) ^ (1 / (2 : ℝ)) * (∫ z,
      productWeight σ z) ^ (1 / (2 : ℝ)) ≤ δ * (∫ z, productWeight σ z) ^ (1 / (2 : ℝ)) := hb
    linarith [hst, h1, htot, hb', hcs']) (inv_pos.mpr hI).le
  rw [mul_inv_cancel_right₀ hI.ne', add_mul, mul_inv_cancel_right₀ hI.ne', mul_assoc (3 * δ),
    ← rpow_neg_one (∫ z, _), ← rpow_add hI, show (1 / 2 : ℝ) + -1 = -(1 / 2) by norm_num] at hdiv
  exact (hdiv.trans_lt hn).le
private lemma mixe3 (a b : ℕ) :
    mixedPartial (a, b) (fun _ : ℝ × ℝ => (1 : ℝ)) = if a = 0 ∧ b = 0 then 1 else 0 := by
  have hd : ∀ c, deriv^[c] (fun _ : ℝ => (1 : ℝ)) = if c = 0 then 1 else 0 := fun c => by
    rcases c with _ | c
    · rfl
    · rw [if_neg c.succ_ne_zero, iterate_succ_apply, show deriv (fun _ : ℝ => (1 :
        ℝ)) = 0 from funext fun t => deriv_const t 1]
      exact funext fun t => iter2 isClosed_empty (fun _ _ => rfl) c (notMem_empty t)
  ext z; have := congrFun (mixedPartial_tensor a b (fun _ => 1) (fun _ => 1)) z
  simp only [one_mul] at this; rw [this, hd a, hd b]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
private lemma spiP4 {k : ℕ} (hk : 1 ≤ k) [Fact (1 ≤ ofReal 2)] (R : weightedSobolevSpace
    (spikeProductWeight ((k : ℝ) * 2)) (k - 1) (ofReal 2) →L[ℝ] weightedSobolevSpace
    (spikeProductWeight ((k : ℝ) * 2)) k (ofReal 2)) (hTR : (partialXOperator (spikeProductWeight
    ((k : ℝ) * 2)) hk (ofReal 2)).comp R = .id ℝ _) :
    √(3 / 2) ≤ ‖R‖ := by
  let s : ℝ := (k : ℝ) * 2; let ω := spikeProductWeight s
  have hω_m := measurable_spikeProductWeight s
  have hω0 : ∀ z, 0 ≤ ω z := fun z => (spikeProductWeight_pos s z).le
  have hωi := integrable_spikeProductWeight s
  refine l2_P7 (measurable_spikeFactor s) (spikeFactor_pos s) (integrable_spikeFactor s)
    (norm_nonneg R) fun δ hδ => ?_
  have h1c : InSmoothSobolevCore ω (k - 1) (ofReal 2) (fun _ => 1) := ⟨contDiff_const, fun β => by
      rw [mixe3]; split_ifs
      · exact (memLp_productWeight_iff (measurable_spikeFactor s) (spikeFactor_pos s) one_le_two
          aestronglyMeasurable_const).mpr (hωi.congr (ae_of_all _ fun z => by
            change spikeProductWeight s z = |(1 : ℝ)| ^ (2 : ℝ) * productWeight (spikeFactor s) z
            rw [abs_one, one_rpow, one_mul]; rfl))
      · exact MemLp.zero⟩
  let w : weightedSobolevSpace ω (k - 1) (ofReal 2) := ⟨jetOfSmooth _ h1c, jetOfSmooth_mem _ h1c⟩
  have hI : 0 < ∫ z, ω z := integral_pos_of_pos₂ (spikeProductWeight_pos s) hωi
  have hwn : ‖w‖ = (∫ z, ω z) ^ (1 / (2 : ℝ)) := by
    have h := norm_jetOfSmooth_rpow hω_m hω0 (k - 1) one_le_two h1c
    rw [sum_eq_single ⟨(0, 0), Nat.zero_le _⟩ (fun β _ hne => by
      rw [mixe3, if_neg (fun ⟨a, b⟩ => hne (Subtype.ext (Prod.ext (Fin.ext a) (Fin.ext b))))]; simp)
        (fun h => (h (Finset.mem_univ _)).elim)] at h
    have h' : ‖w‖ ^ (2 : ℝ) = ∫ z, ω z := by simpa [w, mixe3] using h
    rw [← h', one_div, rpow_rpow_inv (norm_nonneg w) two_ne_zero]
  obtain ⟨_, ⟨v, hv, rfl⟩, hdv⟩ := Metric.mem_closure_iff.mp ((mem_weightedSobolevSpace_iff _).mp (R
    w).2) (min δ (δ * ‖w‖)) (lt_min hδ (mul_pos hδ (by rw [hwn]; positivity)))
  rw [dist_eq_norm, norm_sub_rev] at hdv; let i0 : MultiIndex k := ⟨(0, 0), Nat.zero_le k⟩
  let i1 : MultiIndex k := ⟨(⟨1, Nat.lt_succ_of_le hk⟩, 0), by simp [hk]⟩
  have hvi : ∀ α : MultiIndex k, Integrable (fun z => mixedPartial (α.1.1, α.1.2) v z ^ 2 * ω z) :=
    fun α => ((memLp_productWeight_iff (measurable_spikeFactor s) (spikeFactor_pos s) one_le_two
    (continuous_mixedPartial hv.1 α.2).aestronglyMeasurable).mp (hv.2 α)).congr (ae_of_all _ fun z
    => by dsimp [ω, spikeProductWeight]; rw [rpow_two, sq_abs])
  refine ⟨v, hv.1.of_le (Nat.cast_le.mpr hk), hvi i0, hvi i1, ?_, ?_⟩
  · have hnv : ‖jetOfSmooth v hv‖ ≤ (‖R‖ + δ) * ‖w‖ := by
      have ht := norm_add_le (R w).1 (jetOfSmooth v hv - (R w).1); rw [add_sub_cancel] at ht
      have h1 : ‖(R w).1‖ ≤ ‖R‖ * ‖w‖ := R.le_opNorm w; linarith [hdv.le.trans (min_le_right _ _)]
    have hpir : ({i0, i1} : Finset (MultiIndex k)).sum (fun α => ∫ z, |mixedPartial (α.1.1, α.1.2) v
      z| ^ (2 : ℝ) * ω z) ≤ ‖jetOfSmooth v hv‖ ^ (2 : ℝ) := (norm_jetOfSmooth_rpow hω_m hω0 k
      one_le_two hv) ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      integral_nonneg fun z => mul_nonneg (by positivity)
        (hω0 z)
    rw [sum_pair fun h => by have := congrArg (fun α : MultiIndex k => (α.1.1 : ℕ)) h; simp [i0, i1]
                               at this] at hpir
    simp_rw [rpow_two, sq_abs] at hpir
    exact hpir.trans ((pow_le_pow_left₀ (norm_nonneg _) hnv 2).trans_eq (by
      rw [mul_pow, hwn, ← rpow_two ((∫ z, ω z) ^ _), ← rpow_mul hI.le]; norm_num; exact Or.inl rfl))
  · let j0 : MultiIndex (k - 1) := ⟨(0, 0), Nat.zero_le _⟩
    have hc1 : (R w).1.ofLp i1 = w.1.ofLp j0 :=
      congrArg (fun u => u.1.ofLp j0) (congrArg (fun L => L w) hTR)
    have hlp : (jetOfSmooth v hv - (R w).1).ofLp i1 = ((hv.2 i1).sub (h1c.2 j0)).toLp (fun z =>
      partialX v z - 1) := Lp.ext_iff.mpr
      ((Lp.coeFn_sub _ _).trans (by
        change ((hv.2 i1).toLp _ : ℝ × ℝ → ℝ) - ((R w).1.ofLp i1 : ℝ × ℝ → ℝ) =ᵐ[_] _
        rw [hc1]; exact ((MemLp.coeFn_toLp (hv.2 i1)).sub (MemLp.coeFn_toLp (h1c.2 j0))).trans
          ((EventuallyEq.of_eq (funext fun z => by
            simp [i1, j0, mixe3, mixedPartial_one_zero])).trans (MemLp.coeFn_toLp _).symm)))
    have hmem_sub : MemLp (fun z => partialX v z - 1) (ofReal 2) (weightMeasure ω) :=
      ((hv.2 i1).sub (h1c.2 j0)).ae_eq (EventuallyEq.of_eq (funext fun z => by
        simp [i1, j0, mixe3, mixedPartial_one_zero]))
    have hnr := nrmLp hω_m hω0 two_pos hmem_sub
    have hlp' : (jetOfSmooth v hv - (R w).1).ofLp i1 = hmem_sub.toLp _ := hlp.trans (Lp.ext_iff.mpr
      ((MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm))
    rw [← hlp'] at hnr; simp_rw [rpow_two, sq_abs] at hnr
    exact ((rpow_le_rpow (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hω0 z))
      hnr.symm.le (by norm_num)).trans_eq (by
        rw [← rpow_two, one_div, rpow_rpow_inv (norm_nonneg _) two_ne_zero])).trans
      (((PiLp.norm_apply_le _ i1).trans hdv.le).trans (min_le_left _ _))
/-- Exact sharp minimum `L^2` right-inverse operator norm `√(3 / 2)` (all orders `k ≥ 1`). -/
theorem spikeProductWeight_l2_rightInverse_norm_isLeast {k : ℕ} (hk : 1 ≤ k) [Fact (1 ≤ ofReal 2)] :
    IsLeast {K : ℝ | ∃ R : weightedSobolevSpace (spikeProductWeight ((k : ℝ) * 2)) (k - 1) (ofReal
    2) →L[ℝ] weightedSobolevSpace (spikeProductWeight ((k : ℝ) * 2)) k (ofReal 2), (partialXOperator
    (spikeProductWeight ((k : ℝ) * 2)) hk (ofReal 2)).comp R = .id ℝ _ ∧ K = ‖R‖} (√(3 / 2)) := by
  let s : ℝ := (k : ℝ) * 2
  obtain ⟨_, R₀, hTR₀, hR₀_le⟩ := productWeight_rightInverse_of_cutoffs (measurable_spikeFactor s)
    (spikeFactor_pos s) (integrable_spikeFactor s) hk one_le_two hardy_gaussian_l2_isLeast.1
    (hasVanishingDerivativeCutoffs_spikeFactor hk one_le_two)
  have h32 : (1 + (1 / √2) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(3 / 2) := by
    rw [rpow_two, one_div, inv_pow, sq_sqrt zero_le_two, ← one_div, ← sqrt_eq_rpow]; norm_num
  rw [h32] at hR₀_le; have hlb := fun R hTR => spiP4 hk R hTR
  exact ⟨⟨R₀, hTR₀, (le_antisymm hR₀_le (hlb R₀ hTR₀)).symm⟩, fun K ⟨R, hTR, hK⟩ => hK ▸ hlb R hTR⟩
/-- Canonical isometric identification between the abstract Cauchy completion. -/
theorem weightedSobolevSpace_completion_isometryEquiv (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤
    p)] :
    Nonempty (UniformSpace.Completion (smoothJetRange ω k p) ≃ᵢ weightedSobolevSpace ω k p) := by
  let S : Set (SobolevJet ω k p) := smoothJetRange ω k p
  let W : Set (SobolevJet ω k p) := (weightedSobolevSpace ω k p : Set (SobolevJet ω k p))
  have hSW : closure S = W := Set.ext fun u => (mem_weightedSobolevSpace_iff u).symm
  let inc : S → W := fun x => ⟨x.1, hSW ▸ subset_closure x.2⟩
  have hinc : Isometry inc := fun _ _ => rfl
  have hdense : DenseRange inc := fun y => Metric.mem_closure_iff.mpr fun ε hε => by
    have hyS : y.1 ∈ closure S := by rw [hSW]; exact y.2
    obtain ⟨z, hzS, hzy⟩ := Metric.mem_closure_iff.mp hyS ε hε
    exact ⟨⟨z, hSW ▸ subset_closure hzS⟩, ⟨⟨z, hzS⟩, rfl⟩, hzy⟩
  let _ : CompleteSpace W := ((Submodule.span ℝ
    S).isClosed_topologicalClosure).isComplete.completeSpace_coe
  let f : UniformSpace.Completion S → W := UniformSpace.Completion.extension inc
  have hf₁ : Isometry f := Isometry.of_dist_eq fun x y => UniformSpace.Completion.induction_on₂ x y
    (isClosed_eq ((UniformSpace.Completion.continuous_extension (f := inc)).fst'.dist
    (UniformSpace.Completion.continuous_extension (f := inc)).snd') (continuous_fst.dist
    continuous_snd)) fun a b => by
        have huc := hinc.isUniformInducing.uniformContinuous
        simp only [f, UniformSpace.Completion.extension_coe huc, UniformSpace.Completion.dist_eq]
        exact hinc.dist_eq a b
  have hf_surj : Surjective f := Set.range_eq_univ.mp (Set.Subset.antisymm (subset_univ _)
    (hdense.closure_eq ▸ closure_minimal (by
        rintro _ ⟨a, rfl⟩
        exact ⟨(a : UniformSpace.Completion S), UniformSpace.Completion.extension_coe
          hinc.isUniformInducing.uniformContinuous a⟩)
        hf₁.isUniformInducing.isComplete_range.isClosed))
  exact ⟨{ Equiv.ofBijective f ⟨hf₁.injective, hf_surj⟩ with isometry_toFun := hf₁ }⟩
/-- All-order integer affirmative theorem. -/
theorem mathoverflow_139806_exists (k p : ℕ) (hk : 1 ≤ k) (hp : 1 ≤ p) : ∃ ω : ℝ × ℝ → ℝ, Measurable
    ω ∧ (∀ z : ℝ × ℝ, 0 < ω z) ∧ (∀ z : ℝ × ℝ, ω z ≤ gaussianWeight z) ∧ @AdmissibleWeightedSobolev
    ω k (p : ℝ≥0∞) (p : ℝ≥0∞) ⟨Nat.one_le_cast.mpr hp⟩ ⟨Nat.one_le_cast.mpr hp⟩ := by
  have hp' : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hcast : ofReal (p : ℝ) = (p : ℝ≥0∞) := ENNReal.ofReal_natCast p
  have hfact : Fact (1 ≤ ofReal (p : ℝ)) := ⟨hcast ▸ Nat.one_le_cast.mpr hp⟩
  refine ⟨spikeProductWeight ((k : ℝ) * (p : ℝ)), measurable_spikeProductWeight _,
    spikeProductWeight_pos _, spikeProductWeight_le_gaussian _, ?_⟩
  have hadm := (@admissibleWeightedSobolev_spikeProductWeight k hk (p : ℝ) hp' hfact).1
  simpa only [hcast] using hadm
/-- Main affirmative resolution of MathOverflow 139806. -/
theorem mathoverflow_139806_main : ∃ (ω : ℝ × ℝ → ℝ) (k p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q), 1 ≤ k ∧
    Measurable ω ∧ (∀ z : ℝ × ℝ, 0 < ω z) ∧ @AdmissibleWeightedSobolev ω k (p : ℝ≥0∞) (q : ℝ≥0∞)
          ⟨Nat.one_le_cast.mpr hp⟩ ⟨Nat.one_le_cast.mpr hq⟩ := by
  obtain ⟨ω, hω_m, hωp, _, hadm⟩ := mathoverflow_139806_exists 1 2 le_rfl (by norm_num)
  exact ⟨ω, 1, 2, 2, by norm_num, by norm_num, le_rfl, hω_m, hωp, hadm⟩
/-- Local Kufner-Opic `B_p` condition (`1 ≤ p < ∞`) for a planar weight `ω` on some nonempty. -/
def HasLocalBpCondition (ω : ℝ × ℝ → ℝ) (p : ℝ) : Prop := ∃ x₁ x₂ y₁ y₂ : ℝ, x₁ < x₂ ∧ y₁ < y₂ ∧ ((p
    = 1 → ∃ c : ℝ, 0 < c ∧ ∀ᵐ z ∂(volume.restrict (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂)), c ≤ ω z) ∧ (1 < p → ∫⁻
    z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, ofReal ((ω z) ^ (-1 / (p - 1))) < ⊤))
private lemma l1_bound_of_localBp_rect {ω : ℝ × ℝ → ℝ} (hωm : Measurable ω) (hωp : ∀ᵐ z : ℝ × ℝ, 0 <
    ω z) {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] {x₁ x₂ y₁ y₂ : ℝ} (h1 : p = 1 → ∃ c : ℝ, 0 < c ∧
    ∀ᵐ z ∂(volume.restrict (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂)), c ≤ ω z) (hgt : 1 < p → ∫⁻ z in Ioo x₁ x₂ ×ˢ
    Ioo y₁ y₂, ofReal ((ω z) ^ (-1 / (p - 1))) < ⊤) : ∃ K : ℝ, 0 ≤ K ∧ ∀ F : Lp ℝ (ofReal p)
    (weightMeasure ω), IntegrableOn (F : ℝ × ℝ → ℝ) (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂) ∧
        ∫ z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, |(F : ℝ × ℝ → ℝ) z| ≤ K * ‖F‖ := by
  let Q : Set (ℝ × ℝ) := Ioo x₁ x₂ ×ˢ Ioo y₁ y₂
  have hQm : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hF_int : ∀ F : Lp ℝ (ofReal p) (weightMeasure ω), AEStronglyMeasurable (F : ℝ × ℝ → ℝ) ∧
    Integrable (fun z => |(F : ℝ × ℝ → ℝ) z| ^ p * ω z) ∧
      ∫ z, |(F : ℝ × ℝ → ℝ) z| ^ p * ω z = ‖F‖ ^ p := fun F => by
    have hae := (Lp.aestronglyMeasurable F).ae_eq_mk
    unfold weightMeasure at hae; rw [EventuallyEq, ae_withDensity_iff hωm.ennreal_ofReal] at hae
    have hasm : AEStronglyMeasurable (F : ℝ × ℝ → ℝ) := (Lp.aestronglyMeasurable
      F).stronglyMeasurable_mk.aestronglyMeasurable.congr ((hae.and hωp).mono fun z ⟨h, hpz⟩ => (h
      (ofReal_pos.mpr hpz).ne').symm)
    have hlt := Lp.eLpNorm_lt_top F
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hp0).ne' ofReal_ne_top
      (Lp.aestronglyMeasurable F), toReal_ofReal hp0.le] at hlt
    have hli : (∫⁻ z, ‖(F : ℝ × ℝ → ℝ) z‖ₑ ^ p ∂weightMeasure ω) =
        ∫⁻ z, ofReal (|(F : ℝ × ℝ → ℝ) z| ^ p * ω z) := by
      unfold weightMeasure
      exact (lintegral_withDensity_eq_lintegral_mul₀ hωm.ennreal_ofReal.aemeasurable
        (hasm.aemeasurable.enorm.pow_const p)).trans
        (lintegral_congr_ae (hωp.mono fun z hz => by
          dsimp [Pi.mul_apply]; rw [enorm_eq_ofReal_abs, ofReal_rpow_of_nonneg (abs_nonneg
            _) hp0.le, mul_comm, ← ofReal_mul (rpow_nonneg (abs_nonneg _) p)]; rfl))
    have hfn : ∫⁻ z, ‖|(F : ℝ × ℝ → ℝ) z| ^ p * ω z‖ₑ < ⊤ := by
      refine lt_of_eq_of_lt (lintegral_congr_ae (hωp.mono fun z hz => ?_)) (hli ▸
        (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0)).mp hlt)
      exact enorm_eq_ofReal (mul_nonneg (by positivity) hz.le)
    have hint : Integrable (fun z => |(F : ℝ × ℝ → ℝ) z| ^ p * ω z) :=
      ⟨(hasm.norm.aemeasurable.pow_const p).aestronglyMeasurable.mul hωm.aestronglyMeasurable, hfn⟩
    refine ⟨hasm, hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (hωp.mono fun z hz => mul_nonneg (by positivity) hz.le)
      hint.1, ← hli, Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ofReal_pos.mpr hp0).ne' ofReal_ne_top (Lp.aestronglyMeasurable F), toReal_ofReal hp0.le,
      ← toReal_rpow, one_div, rpow_inv_rpow toReal_nonneg hp0.ne']
  rcases eq_or_lt_of_le hp with rfl | hp1
  · obtain ⟨c, hc, hcw⟩ := h1 rfl; refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun F => ?_⟩
    obtain ⟨hasm, hint, hv⟩ := hF_int F
    have hle : ∀ᵐ z ∂volume.restrict Q, |(F : ℝ × ℝ → ℝ) z| ≤ c⁻¹ * (|(F : ℝ × ℝ → ℝ) z| ^ (1 : ℝ) *
      ω z) :=
      hcw.mono fun z hz => by
        rw [rpow_one, ← mul_assoc, mul_comm c⁻¹, mul_assoc]
        exact le_mul_of_one_le_right (abs_nonneg _) ((le_inv_mul_iff₀ hc).mpr (by linarith))
    have hiQ : IntegrableOn (F : ℝ × ℝ → ℝ) Q := (hint.integrableOn.const_mul c⁻¹).mono'
      hasm.restrict (hle.mono fun _ h => h)
    refine ⟨hiQ, (integral_mono_ae hiQ.norm (hint.integrableOn.const_mul c⁻¹) hle).trans ?_⟩
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hint
      (hωp.mono fun _ hz => mul_nonneg (by positivity) hz.le)).trans_eq
        (hv.trans (rpow_one _))) (inv_nonneg.mpr hc.le)
  · let q : ℝ := p / (p - 1); have hp1' : 0 < p - 1 := sub_pos.mpr hp1
    have hq0 : 0 < q := div_pos hp0 hp1'
    have hconj : p.HolderConjugate q := holderConjugate_iff.mpr ⟨hp1,
      by dsimp [q]; field_simp [hp0.ne', hp1'.ne']; ring⟩
    have hgi : IntegrableOn (fun z => ω z ^ (-1 / (p - 1))) Q := ⟨(hωm.pow_const
      _).aestronglyMeasurable.restrict, lt_of_eq_of_lt
        (lintegral_congr_ae ((ae_restrict_of_ae hωp).mono fun z hz => by
          exact enorm_eq_ofReal (rpow_pos_of_pos hz _).le)) (hgt hp1)⟩
    have hmg : MemLp (fun z => ω z ^ (-1 / p)) (ofReal q) (volume.restrict Q) := by
      change eLpNorm _ _ _ < ⊤
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hq0).ne' ofReal_ne_top
        (hωm.pow_const _).aestronglyMeasurable.restrict, toReal_ofReal hq0.le]
      refine rpow_lt_top_of_nonneg (by positivity) (ne_of_lt (lt_of_eq_of_lt
        (lintegral_congr_ae ((ae_restrict_of_ae hωp).mono fun z hz => ?_)) (hgt hp1)))
      dsimp; rw [enorm_eq_ofReal (rpow_pos_of_pos hz _).le, ofReal_rpow_of_nonneg (rpow_pos_of_pos
        hz _).le hq0.le, ← rpow_mul hz.le, show -1 / p * q = -1 / (p - 1)
        by dsimp [q]; field_simp [hp0.ne', hp1'.ne']]
    refine ⟨(∫ z in Q, ω z ^ (-1 / (p - 1))) ^ (1 / q), rpow_nonneg (integral_nonneg_of_ae
      ((ae_restrict_of_ae hωp).mono fun _ hz => (rpow_pos_of_pos hz _).le)) _, fun F => ?_⟩
    obtain ⟨hasm, hint, hv⟩ := hF_int F
    have hmf : MemLp (fun z => |(F : ℝ × ℝ → ℝ) z| * ω z ^ (1 / p)) (ofReal p) (volume.restrict Q)
      := by
      change eLpNorm _ _ _ < ⊤
      have hsm : AEStronglyMeasurable (fun z => |(F : ℝ × ℝ → ℝ) z| * ω z ^ (1 / p))
          (volume.restrict Q) :=
        (hasm.norm.mul (hωm.pow_const (1 / p)).aestronglyMeasurable).restrict
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hp0).ne' ofReal_ne_top hsm,
        toReal_ofReal hp0.le]
      refine rpow_lt_top_of_nonneg (by positivity) (ne_of_lt (lt_of_eq_of_lt
        (lintegral_congr_ae ((ae_restrict_of_ae hωp).mono fun z hz => ?_)) hint.integrableOn.2))
      dsimp; rw [enorm_eq_ofReal (mul_nonneg (abs_nonneg _) (rpow_pos_of_pos hz _).le),
        ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) (rpow_pos_of_pos hz _).le) hp0.le,
        mul_rpow (abs_nonneg _) (rpow_pos_of_pos hz _).le, ← rpow_mul hz.le, one_div_mul_cancel
        hp0.ne', rpow_one, enorm_eq_ofReal (mul_nonneg (by positivity) hz.le)]
    have hcancel : ∀ᵐ z ∂volume.restrict Q, (|(F : ℝ × ℝ → ℝ) z| * ω z ^ (1 / p)) * ω z ^ (-1 / p)
      = |(F : ℝ × ℝ → ℝ) z| :=
      (ae_restrict_of_ae hωp).mono fun z hz => by
        rw [mul_assoc, ← rpow_add hz, neg_div, add_neg_cancel, rpow_zero, mul_one]
    have hiQ : IntegrableOn (F : ℝ × ℝ → ℝ) Q := ⟨hasm.restrict, ((lintegral_congr_ae
      (((ae_restrict_of_ae hωp).and hcancel).mono fun z ⟨hz, hc⟩ => by
            have h1 := mul_nonneg (abs_nonneg ((F : ℝ × ℝ → ℝ) z)) (rpow_pos_of_pos hz (1 / p)).le
            have h2 := (rpow_pos_of_pos hz (-1 / p)).le
            exact ((enorm_eq_ofReal_abs _).trans ((congrArg ofReal hc).symm.trans (ofReal_mul
              h1))).trans (congrArg₂ (· * ·) (enorm_eq_ofReal h1).symm (enorm_eq_ofReal
              h2).symm))).trans_le
        (lintegral_mul_le_Lp_mul_Lq _ hconj hmf.aestronglyMeasurable.aemeasurable.enorm
          hmg.aestronglyMeasurable.aemeasurable.enorm)).trans_lt (mul_lt_top
        (by have : eLpNorm _ _ _ < ⊤ := hmf; rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal
              (ofReal_pos.mpr hp0).ne' ofReal_ne_top hmf.aestronglyMeasurable,
              toReal_ofReal hp0.le] at this)
        (by have : eLpNorm _ _ _ < ⊤ := hmg; rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal
              (ofReal_pos.mpr hq0).ne' ofReal_ne_top hmg.aestronglyMeasurable,
              toReal_ofReal hq0.le] at this))⟩
    have hb := integral_mul_norm_le_Lp_mul_Lq hconj hmf hmg
    have he0 : ∫ z in Q, |(F : ℝ × ℝ → ℝ) z| = ∫ z in Q, ‖|(F : ℝ × ℝ → ℝ) z| * ω z ^ (1 / p)‖ * ‖ω
      z ^ (-1 / p)‖ :=
      integral_congr_ae (((ae_restrict_of_ae hωp).and hcancel).mono fun z ⟨hz, hc⟩ => by
        dsimp only; rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
          (rpow_pos_of_pos hz _).le), abs_of_pos (rpow_pos_of_pos hz _), hc])
    have he1 : ∫ z in Q, ‖|(F : ℝ × ℝ → ℝ) z| * ω z ^ (1 / p)‖ ^ p = ∫ z in Q, |(F : ℝ × ℝ → ℝ) z| ^
      p * ω z :=
      integral_congr_ae ((ae_restrict_of_ae hωp).mono fun z hz => by
        dsimp only; rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (rpow_pos_of_pos hz
          _).le), mul_rpow (abs_nonneg _) (rpow_pos_of_pos hz _).le, ← rpow_mul hz.le,
          one_div_mul_cancel hp0.ne', rpow_one])
    have he2 : ∫ z in Q, ‖ω z ^ (-1 / p)‖ ^ q = ∫ z in Q, ω z ^ (-1 / (p - 1)) :=
      integral_congr_ae ((ae_restrict_of_ae hωp).mono fun z hz => by
        dsimp only; rw [norm_eq_abs, abs_of_pos (rpow_pos_of_pos hz _), ← rpow_mul hz.le,
          show -1 / p * q = -1 / (p - 1) by dsimp [q]; field_simp [hp0.ne', hp1'.ne']])
    have hFb : (∫ z in Q, |(F : ℝ × ℝ → ℝ) z| ^ p * ω z) ^ (1 / p) ≤ ‖F‖ := (rpow_le_rpow
      (integral_nonneg_of_ae ((ae_restrict_of_ae hωp).mono fun _ hz => mul_nonneg (by positivity)
      hz.le)) (hv ▸ setIntegral_le_integral hint (hωp.mono fun _ hz => mul_nonneg (by positivity)
        hz.le)) (by positivity)).trans_eq
        (by rw [one_div, rpow_rpow_inv (norm_nonneg F) hp0.ne'])
    rw [← he0, he1, he2, mul_comm] at hb
    exact ⟨hiQ, hb.trans (mul_le_mul_of_nonneg_left hFb (rpow_nonneg (integral_nonneg_of_ae
      ((ae_restrict_of_ae hωp).mono fun _ hz => (rpow_pos_of_pos hz _).le)) _))⟩
private lemma ibp_rpow_iterate_deriv {y₀ b' b : ℝ} (hyb' : y₀ < b') (hb'b : b' < b) : ∀ (m : ℕ) {ψ :
    ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → (∀ y, b' ≤ y → ψ y = 0) → ∫ y in Ioo y₀ b, (y - y₀) ^ m *
    deriv^[m + 1] ψ y = (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * ψ y₀ := by
  have hyb : y₀ < b := hyb'.trans hb'b
  have hzb : ∀ {ψ : ℝ → ℝ}, (∀ y, b' ≤ y → ψ y = 0) → ∀ j, deriv^[j] ψ b = 0 := fun h0 j => iter2
    isClosed_Iic (fun _ hy => h0 _ (le_of_not_ge hy)) j (not_le.mpr hb'b)
  intro m; induction m with
  | zero =>
    intro ψ hψ h0
    have := integral_eq_sub_of_hasDerivAt (f := ψ) (fun y _ => (hψ.differentiable (by simp)
      y).hasDerivAt)
      ((contDiff_iterate_deriv hψ 1).continuous.intervalIntegrable y₀ b)
    rw [show ψ b = 0 from hzb h0 0, zero_sub, integral_of_le hyb.le, integral_Ioc_eq_integral_Ioo]
      at this
    simpa using this
  | succ m ih =>
    intro ψ hψ h0; have hc1 := (contDiff_iterate_deriv hψ (m + 1)).continuous
    have hc2 := (contDiff_iterate_deriv hψ (m + 2)).continuous
    have hf1 : Continuous fun y => ((m + 1 : ℕ) : ℝ) * ((y - y₀) ^ m * deriv^[m + 1] ψ y) :=
      continuous_const.mul (((continuous_id.sub continuous_const).pow m).mul hc1)
    have hf2 : Continuous fun y => (y - y₀) ^ (m + 1) * deriv^[m + 2] ψ y := ((continuous_id.sub
      continuous_const).pow (m + 1)).mul hc2
    have hfc' := integral_eq_sub_of_hasDerivAt (f := fun y => (y - y₀) ^ (m + 1) * deriv^[m + 1] ψ
      y) (f' := fun y => ((m + 1 : ℕ) : ℝ) * ((y - y₀) ^ m * deriv^[m + 1] ψ y) + (y - y₀) ^ (m + 1)
      * deriv^[m + 2] ψ y) (fun y _ => ((((hasDerivAt_id y).sub_const y₀).pow (m + 1)).mul
      ((iterate_succ_apply' deriv (m + 1) ψ).symm ▸ ((contDiff_iterate_deriv hψ (m +
      1)).differentiable (by simp) y).hasDerivAt)).congr_deriv
      (by dsimp only [id_eq, Pi.pow_apply, Nat.succ_eq_add_one]; rw [Nat.add_sub_cancel]; push_cast;
            ring))
      ((hf1.add hf2).intervalIntegrable y₀ b)
    rw [hzb h0 (m + 1), mul_zero, sub_self, zero_pow m.succ_ne_zero, zero_mul, sub_zero,
      integral_of_le hyb.le, integral_Ioc_eq_integral_Ioo, integral_add
      (hf1.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hf2.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self), integral_const_mul, ih hψ
      h0] at hfc'
    rw [show ∫ y in Ioo y₀ b, (y - y₀) ^ (m + 1) * deriv^[m + 2] ψ y =
        -(((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * ψ y₀)) by linarith,
      Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ) (m + 1)]; ring
private lemma false_of_jump_ibp {k : ℕ} (hk : 1 ≤ k) {x₁ x₂ y₁ y₂ y₀ r : ℝ} (hx : x₁ < x₂) (hr : 0 <
    r) (hyr1 : y₁ < y₀ - r) (hyr2 : y₀ + r < y₂) {u₀ u₁ uk : ℝ × ℝ → ℝ} (huki : IntegrableOn uk (Ioo
    x₁ x₂ ×ˢ Ioo y₁ y₂)) (_ : IntegrableOn u₁ (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂)) (hby : ∀ ψ₁ ψ₂ : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ₁ → ContDiff ℝ (⊤ : ℕ∞) ψ₂ → (∀ x ∉ Ioo x₁ x₂, ψ₁ x = 0) → (∀ y ∉ Ioo y₁
    y₂, ψ₂ y = 0) → ∫ z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, uk z * (deriv ψ₁ z.1 * ψ₂ z.2) = (-1 : ℝ) ^ k * ∫
    z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, u₀ z * (deriv ψ₁ z.1 * deriv^[k] ψ₂ z.2)) (hbx : ∀ ψ₁ ψ₂ : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ₁ → ContDiff ℝ (⊤ : ℕ∞) ψ₂ → (∀ x ∉ Ioo x₁ x₂, ψ₁ x = 0) → (∀ y ∉ Ioo y₁
    y₂, ψ₂ y = 0) → ∫ z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, u₀ z * (deriv ψ₁ z.1 * deriv^[k] ψ₂ z.2) = -∫ z
    in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, u₁ z * (ψ₁ z.1 * deriv^[k] ψ₂ z.2)) (hu₁_eq : ∀ᵐ z ∂volume.restrict
    (Ioo x₁ x₂ ×ˢ Ioo (y₀ - r) (y₀ + r)),
      u₁ z = if y₀ < z.2 then (z.2 - y₀) ^ (k - 1) / ((k - 1).factorial : ℝ) else 0) : False := by
  let Q := Ioo x₁ x₂ ×ˢ Ioo y₁ y₂
  have hQm : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  let xc := (x₁ + x₂) / 2; let δx := (x₂ - x₁) / 6; have hδx : 0 < δx := by dsimp [δx]; linarith
  obtain ⟨βx, hβx_cd, hβx_01, hβx_in, hβx_out⟩ := exists_smooth_plateau_bump xc hδx
  have hIx : 0 < ∫ x in Ioo x₁ x₂, βx x := by
    have hbi : IntegrableOn βx (Ioo x₁ x₂) :=
      hβx_cd.continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hs : Ioo (xc - δx / 2) (xc + δx / 2) ⊆ Ioo x₁ x₂ := fun t ht =>
      ⟨by dsimp [xc, δx] at ht; linarith [ht.1], by dsimp [xc, δx] at ht; linarith [ht.2]⟩
    have h1 := (setIntegral_mono_on (integrableOn_const (by simp)) (hbi.mono_set hs)
      measurableSet_Ioo
      fun t ht => (hβx_in t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ge).trans
      (setIntegral_mono_set hbi (ae_of_all _ fun t => (hβx_01 t).1) (Eventually.of_forall hs))
    exact hδx.trans_le
      (by simpa [volume_real_Ioo, show xc + δx / 2 - (xc - δx / 2) = δx by ring, hδx.le] using h1)
  let ψ₁ : ℝ → ℝ := fun x => βx x / ∫ t in Ioo x₁ x₂, βx t
  have hψ₁c : ContDiff ℝ (⊤ : ℕ∞) ψ₁ := hβx_cd.div_const _
  have hψ₁o : ∀ x ∉ Ioo x₁ x₂, ψ₁ x = 0 := fun x hx => by
    simp [ψ₁,
      hβx_out x fun h => hx
      ⟨by dsimp [xc, δx] at h; linarith [h.1], by dsimp [xc, δx] at h; linarith [h.2]⟩]
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc x₁ x₂)
    (contDiff_iterate_deriv hψ₁c 1).continuous.continuousOn
  let δn : ℕ → ℝ := fun n => r / ((n : ℝ) + 2)
  have hex2 : ∀ n : ℕ, ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ (∀ y ∈ Icc
    (y₀ - δn n / 2) (y₀ + δn n / 2), φ y = 1) ∧ (∀ y ∉ Ioo (y₀ - 2 * (δn n / 2)) (y₀ + 2 * (δn n /
    2)), φ y = 0) := fun n => exists_smooth_plateau_bump y₀ (half_pos (div_pos hr (by positivity)))
  choose ψ₂ hψ₂c hψ₂b hψ₂i hψ₂o using hex2
  have hψ₂z : ∀ n y, y ∉ Ioo (y₀ - δn n) (y₀ + δn n) → ψ₂ n y = 0 := fun n y hy => hψ₂o n y
    (by rwa [mul_div_cancel₀ _ two_ne_zero])
  have hev : ∀ n, ∫ z in Q, uk z * (deriv ψ₁ z.1 * ψ₂ n z.2) = -1 := fun n => by
    have hδr : δn n < r := div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have ho2 : ∀ y ∉ Ioo y₁ y₂, ψ₂ n y = 0 := fun y hy => hψ₂z n y fun h => hy
      ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [hby ψ₁ (ψ₂ n) hψ₁c (hψ₂c n) hψ₁o ho2, hbx ψ₁ (ψ₂ n) hψ₁c (hψ₂c n) hψ₁o ho2]
    let fk : ℝ → ℝ := fun y => if y₀ < y then (y - y₀) ^ (k - 1) / ((k - 1).factorial : ℝ) else 0
    have hc : ∫ z in Q, u₁ z * (ψ₁ z.1 * deriv^[k] (ψ₂ n) z.2) = (∫ x in Ioo x₁ x₂, ψ₁ x) * ∫ y in
      Ioo y₁ y₂, fk y * deriv^[k] (ψ₂ n) y :=
      (integral_congr_ae (by
        filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' (measurableSet_Ioo.prod
          measurableSet_Ioo)).mp hu₁_eq), ae_restrict_mem hQm] with z hz hzQ
        by_cases hzr : z.2 ∈ Ioo (y₀ - r) (y₀ + r)
        · rw [hz ⟨hzQ.1, hzr⟩]; ring
        · rw [iter2 isClosed_Icc (fun t ht => hψ₂z n t (Ioo_subset_Icc_self.mt
            ht)) k fun h => hzr ⟨by linarith [h.1], by linarith [h.2]⟩]; ring)).trans
        (setIntegral_prod_mul (μ := volume) (ν := volume) ψ₁ _ _ _)
    have hyi : ∫ y in Ioo y₁ y₂, fk y * deriv^[k] (ψ₂ n) y = (1 / ((k - 1).factorial : ℝ)) * ∫ y in
      Ioo y₀ y₂, (y - y₀) ^ (k - 1) * deriv^[k] (ψ₂ n) y :=
          by
      rw [setIntegral_congr_fun measurableSet_Ioo (g := (Ioo y₀ y₂).indicator fun y =>
          (1 / ((k - 1).factorial : ℝ)) * ((y - y₀) ^ (k - 1) * deriv^[k] (ψ₂ n) y)) (fun y hy => by
          by_cases h0 : y₀ < y
          · have hm0 : y ∈ Ioo y₀ y₂ := ⟨h0, hy.2⟩; simp only [fk, if_pos h0, indicator_of_mem hm0];
              ring
          · simp [fk, h0, show y ∉ Ioo y₀ y₂ from fun h => h0 h.1]),
        setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right (fun y (hy : y ∈ Ioo y₀ y₂) => show y ∈ Ioo y₁ y₂ from
          ⟨by linarith [hy.1], hy.2⟩), integral_const_mul]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp only [Nat.add_sub_cancel] at hyi ⊢
    rw [hc, show ∫ x in Ioo x₁ x₂, ψ₁ x = 1 from (integral_div _ _).trans (div_self hIx.ne'),
      one_mul, hyi, ibp_rpow_iterate_deriv (b' := y₀ + δn n)
      (by linarith [div_pos hr (by positivity : (0 : ℝ) < n + 2)])
        (by linarith) m (hψ₂c n) (fun y hy => hψ₂z n y fun h => not_lt.mpr hy h.2),
      hψ₂i n y₀
        (by have := div_pos hr (by positivity : (0 : ℝ) < n + 2); dsimp [δn] at *; constructor <;>
              linarith),
      mul_one, mul_neg, ← mul_assoc]
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    have h1 : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 :=
      by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [show -((-1 : ℝ) ^ (m + 1) * (1 / (m.factorial : ℝ)) * ((-1 : ℝ) ^ (m + 1) * (m.factorial :
      ℝ))) = -((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) by field_simp, h1]
  have hnul : volume.restrict Q {z | z.2 = y₀} = 0 := (Measure.restrict_apply_eq_zero' hQm).mpr
    (measure_mono_null (fun _ hz => mk_mem_prod (mem_univ _) (mem_singleton_iff.mpr hz.1))
    (by change (volume.prod volume) (univ ×ˢ {y₀}) = 0; simp))
  have ht0 : Tendsto (fun n => ∫ z in Q, uk z * (deriv ψ₁ z.1 * ψ₂ n z.2)) atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∫ _ in Q, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun z => max M₁ 0 * |uk z|) (fun n =>
      huki.1.mul (((contDiff_iterate_deriv hψ₁c 1).continuous.comp continuous_fst).mul ((hψ₂c
      n).continuous.comp continuous_snd)).aestronglyMeasurable.restrict)
      (huki.norm.const_mul _) (fun n => (ae_restrict_mem hQm).mono fun z hz => by
        rw [norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hψ₂b n z.2).1, mul_comm (max M₁ 0)]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (hψ₂b n
          z.2).2).trans ((norm_eq_abs _ ▸ hM₁ z.1 (Ioo_subset_Icc_self hz.1)).trans (le_max_left _
          _))) (abs_nonneg _))
      (Eventually.mono (compl_mem_ae_iff.mpr hnul) fun z hz => by
        have hp : 0 < |z.2 - y₀| := abs_pos.mpr (sub_ne_zero.mpr hz)
        obtain ⟨N, hN⟩ := exists_nat_gt (r / |z.2 - y₀|)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        have hlt : δn n < |z.2 - y₀| := (div_lt_iff₀ (by positivity)).mpr (by
          have h1 : r < ((n : ℝ) + 2) * |z.2 - y₀| := (div_lt_iff₀ hp).mp (hN.trans
            (by linarith [Nat.cast_le (α := ℝ).mpr hn]));
            linarith [mul_comm |z.2 - y₀| ((n : ℝ) + 2)])
        simp [hψ₂z n z.2 fun h => hlt.not_ge (abs_lt.mpr
          ⟨by linarith [h.1], by linarith [h.2]⟩).le])
  linarith [tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hev n).symm) ht0]
private lemma iter5 {c d : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (h0 : ∀ t ∉ Ioo c d, ψ t = 0) (j : ℕ) {t : ℝ} (ht : t ∉ Ioo c d) : deriv^[j] ψ t = 0 := by
  have hc0 : ∀ s ∉ Icc c d, ψ s = 0 := fun s hs => h0 s (Ioo_subset_Icc_self.mt hs)
  by_cases hc : t ∈ Icc c d
  · refine tendsto_nhds_unique (((contDiff_iterate_deriv hψ j).continuous.tendsto t).comp
      (by simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
            (if t = c then (-1 : ℝ) else 1)).const_add t))
      (tendsto_const_nhds.congr fun n => (iter2 isClosed_Icc hc0 j fun hm => ?_).symm)
    have hd : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases he : t = c
    · have hml := hm.1; rw [if_pos he, he] at hml; rw [one_div] at hd; linarith
    · have htd : t = d := le_antisymm hc.2 (not_lt.mp fun h2 => ht ⟨lt_of_le_of_ne hc.1 (Ne.symm
        he), h2⟩)
      have hmr := hm.2; rw [if_neg he, htd] at hmr; rw [one_div] at hd; linarith
  · exact iter2 isClosed_Icc hc0 j hc
private lemma rect_ibp_1d {c d : ℝ} (hcd : c < d) (r : ℕ) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ r φ) (hψ :
    ContDiff ℝ (⊤ : ℕ∞) ψ) (h0 : ∀ t ∉ Ioo c d, ψ t = 0) :
    ∫ t in Ioo c d, deriv^[r] φ t * ψ t = (-1 : ℝ) ^ r * ∫ t in Ioo c d, φ t * deriv^[r] ψ t := by
  have hv : ∀ j t, t ∉ Ioo c d → deriv^[j] ψ t = 0 := fun j _ => iter5 hψ h0 j
  induction r generalizing ψ with
  | zero => simp
  | succ r ih =>
    have hd : ContDiff ℝ 1 (deriv^[r] φ) := by
      have : ∀ i ≤ r, ContDiff ℝ (r + 1 - i : ℕ) (deriv^[i] φ) := fun i => by
        induction i with
        | zero => intro _; exact hφ
        | succ i ihi =>
          intro hi; rw [iterate_succ_apply']
          have h : ContDiff ℝ (((r - i) + 1 : ℕ)) (deriv^[i] φ) := (show r + 1 - i = (r - i) + 1
            by omega) ▸ ihi (by omega)
          simpa only [show r + 1 - (i + 1) = r - i by omega] using
            (contDiff_succ_iff_deriv.mp h).2.2
      simpa using this r le_rfl
    have hc1 := hd.continuous; have hc2 := hd.continuous_deriv le_rfl
    have hfc' := integral_eq_sub_of_hasDerivAt (f := fun t => deriv^[r] φ t * ψ t) (f' := fun t =>
      deriv (deriv^[r] φ) t * ψ t + deriv^[r] φ t * deriv ψ t) (fun t _ => (hd.differentiable
      one_ne_zero t).hasDerivAt.mul (hψ.differentiable (by simp) t).hasDerivAt)
      (((hc2.mul hψ.continuous).add (hc1.mul (contDiff_iterate_deriv hψ
        1).continuous)).intervalIntegrable c d)
    rw [show ψ c = 0 from hv 0 c (by simp), show ψ d = 0 from hv 0 d (by simp), mul_zero, mul_zero,
      sub_self,
      integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo,
      integral_add (f := fun t => deriv (deriv^[r] φ) t * ψ t) (g := fun t => deriv^[r] φ t * deriv
        ψ t) ((hc2.mul hψ.continuous).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((hc1.mul (contDiff_iterate_deriv hψ 1).continuous).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)] at hfc'
    rw [iterate_succ_apply', show ∫ t in Ioo c d, deriv (deriv^[r] φ) t * ψ t =
        -∫ t in Ioo c d, deriv^[r] φ t * deriv ψ t by linarith,
      show (∫ t in Ioo c d, deriv^[r] φ t * deriv ψ t) = (-1 : ℝ) ^ r * ∫ t in Ioo c d, φ t *
        deriv^[r] (deriv^[1] ψ) t from ih (hφ.of_le (Nat.cast_le.mpr r.le_succ))
        (contDiff_iterate_deriv hψ 1) (hv 1) (fun j _ => iter5 (contDiff_iterate_deriv hψ 1) (hv 1)
        j), pow_succ]
    simp only [iterate_one, ← iterate_succ_apply deriv r ψ]; ring
private lemma rectIntCon {ω : ℝ × ℝ → ℝ} (hω_m : Measurable ω) (hωp : ∀ᵐ z, 0 < ω z) {p : ℝ}
    [Fact (1 ≤ ofReal p)] {x₁ x₂ y₁ y₂ K : ℝ} (hK0 : 0 ≤ K) (hL1 : ∀ F : Lp ℝ (ofReal p)
    (weightMeasure ω), IntegrableOn (F : ℝ × ℝ → ℝ) (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂) ∧ ∫ z in Ioo x₁ x₂ ×ˢ
    Ioo y₁ y₂, |(F : ℝ × ℝ → ℝ) z| ≤ K * ‖F‖) {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ) : Continuous fun F
    : Lp ℝ (ofReal p) (weightMeasure ω) =>
      ∫ z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, (F : ℝ × ℝ → ℝ) z * Φ z := by
  let Q := Ioo x₁ x₂ ×ˢ Ioo y₁ y₂
  have hQm : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc x₁ x₂
    ×ˢ Icc y₁ y₂) hΦ.continuousOn
  let M := max B 0
  have hM : ∀ z ∈ Q, |Φ z| ≤ M := fun z hz => (norm_eq_abs _ ▸ hB z ⟨Ioo_subset_Icc_self hz.1,
    Ioo_subset_Icc_self hz.2⟩).trans (le_max_left _ _)
  have hi : ∀ F : Lp ℝ (ofReal p) (weightMeasure ω), IntegrableOn (fun z => (F : ℝ × ℝ → ℝ) z * Φ z)
    Q := fun F => ((hL1 F).1.norm.mul_const M).mono' ((hL1 F).1.1.mul
    hΦ.aestronglyMeasurable.restrict)
      ((ae_restrict_mem hQm).mono fun z hz => by
        rw [norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hM z hz) (abs_nonneg _))
  refine continuous_iff.mpr fun U ε hε => ⟨ε / (M * K + 1), div_pos hε (by positivity), fun V hVU =>
    ?_⟩
  rw [dist_eq, ← integral_sub (hi V) (hi U), integral_congr_ae (g := fun z => ((V - U : Lp ℝ _ _) :
    ℝ × ℝ → ℝ) z * Φ z) (by
    have hc := Lp.coeFn_sub V U; unfold weightMeasure at hc
    rw [EventuallyEq, ae_withDensity_iff hω_m.ennreal_ofReal] at hc
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_of_ae hωp] with z hz hp
    exact ((congrArg (· * Φ z) (hz (ofReal_pos.mpr hp).ne')).trans (sub_mul _ _ _)).symm)];
      rw [dist_eq_norm] at hVU
  calc |∫ z in Q, ((V - U : Lp ℝ _ _) : ℝ × ℝ → ℝ) z * Φ z|
      ≤ ∫ z in Q, M * |((V - U : Lp ℝ _ _) : ℝ × ℝ → ℝ) z| := (norm_eq_abs _ ▸
        norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hi _).norm
          ((hL1 _).1.norm.const_mul M) hQm fun z hz => by
            rw [norm_eq_abs, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM z hz)
              (abs_nonneg _))
    _ ≤ M * (K * ‖V - U‖) := (integral_const_mul M _).trans_le (mul_le_mul_of_nonneg_left (hL1 _).2
          (le_max_right _ _))
    _ < (M * K + 1) * (ε / (M * K + 1)) :=
          by have h1 : 0 ≤ M * K := mul_nonneg (le_max_right B 0) hK0; nlinarith only [h1,
          norm_nonneg (V - U), hVU]
    _ = ε := mul_div_cancel₀ ε (by positivity)
private lemma rect_ibp_2d {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) (a b : ℕ) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ (a + b : ℕ) v) {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ (⊤ : ℕ∞) ψ₁) (hψ₂ : ContDiff ℝ
    (⊤ : ℕ∞) ψ₂) (ho₁ : ∀ x ∉ Ioo x₁ x₂, ψ₁ x = 0) (ho₂ : ∀ y ∉ Ioo y₁ y₂, ψ₂ y = 0) : ∫ z in Ioo x₁
    x₂ ×ˢ Ioo y₁ y₂, mixedPartial (a, b) v z * (ψ₁ z.1 * ψ₂ z.2) = (-1 : ℝ) ^ (a + b) * ∫ z in Ioo
    x₁ x₂ ×ˢ Ioo y₁ y₂, v z * (deriv^[a] ψ₁ z.1 * deriv^[b] ψ₂
        z.2) := by
  have hx_it : ∀ r (w : ℝ × ℝ → ℝ) z, partialX^[r] w z = deriv^[r] (fun x => w (x, z.2)) z.1 := by
    intro r; induction r with
    | zero => intro _ _; rfl
    | succ r ih => intro w z; simp only [iterate_succ_apply', partialX]; exact congrArg (fun f =>
        deriv f z.1) (funext fun x => ih w (x, z.2))
  have hy_it : ∀ r (w : ℝ × ℝ → ℝ) z, partialY^[r] w z = deriv^[r] (fun y => w (z.1, y)) z.2 := by
    intro r; induction r with
    | zero => intro _ _; rfl
    | succ r ih => intro w z; simp only [iterate_succ_apply', partialY]; exact congrArg (fun f =>
        deriv f z.2) (funext fun y => ih w (z.1, y))
  have hfi : ∀ (g : ℝ × ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ), Continuous g → Continuous φ₁ → Continuous φ₂ →
    Integrable (fun z : ℝ × ℝ => g z * (φ₁ z.1 * φ₂ z.2)) ((volume.restrict (Ioo x₁ x₂)).prod
    (volume.restrict (Ioo y₁ y₂))) := fun g φ₁ φ₂ hg h1 h2 => (Measure.prod_restrict (μ := volume)
    (ν := volume) (Ioo x₁ x₂) (Ioo y₁ y₂)).symm ▸ ((hg.mul ((h1.comp continuous_fst).mul (h2.comp
    continuous_snd))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hxa : ContDiff ℝ b (partialX^[a] v) := (cont1 hv (a := a) (b := 0) (by omega)).of_le
    (Nat.cast_le.mpr (by omega))
  have hc1 := (contDiff_iterate_deriv hψ₁ a).continuous; have hc2 := (contDiff_iterate_deriv hψ₂
    b).continuous
  change ∫ z, _ ∂(volume.prod volume).restrict _ = _
  rw [← Measure.prod_restrict, integral_prod _ (hfi _ _ _ (cont1 hv le_rfl).continuous
    hψ₁.continuous hψ₂.continuous), setIntegral_congr_fun measurableSet_Ioo fun x _ => show _ = (-1
    : ℝ) ^ b * ∫ y in Ioo y₁ y₂,
      partialX^[a] v (x, y) * (ψ₁ x * deriv^[b] ψ₂ y) by
      simp_rw [show ∀ y, mixedPartial (a, b) v (x, y) * (ψ₁ x * ψ₂ y) = ψ₁ x * (deriv^[b] (fun t =>
        partialX^[a] v (x, t)) y * ψ₂ y) from
          fun y => by unfold mixedPartial; rw [hy_it b (partialX^[a] v) (x, y)]; ring,
        show ∀ y, partialX^[a] v (x, y) * (ψ₁ x * deriv^[b] ψ₂ y) = ψ₁ x * (partialX^[a] v (x, y) *
          deriv^[b] ψ₂ y) from fun _ => by ring];
          rw [integral_const_mul, rect_ibp_1d (φ := fun t => partialX^[a] v (x, t)) hy b (hxa.comp
          (contDiff_const.prodMk contDiff_id)) hψ₂ ho₂, integral_const_mul]; ring,
    integral_const_mul, ← integral_prod _ (hfi _ _ _ hxa.continuous hψ₁.continuous hc2),
    integral_prod_symm _ (hfi _ _ _ hxa.continuous hψ₁.continuous hc2),
    setIntegral_congr_fun measurableSet_Ioo fun y _ => show _ = (-1 : ℝ) ^ a * ∫ x in Ioo x₁ x₂, v
      (x, y) * (deriv^[a] ψ₁ x * deriv^[b] ψ₂ y) by
      simp_rw [show ∀ x, partialX^[a] v (x, y) * (ψ₁ x * deriv^[b] ψ₂
        y) = deriv^[b] ψ₂ y * (deriv^[a] (fun s => v (s, y)) x * ψ₁ x) from
          fun x => by rw [hx_it a v (x, y)]; ring,
        show ∀ x, v (x, y) * (deriv^[a] ψ₁ x * deriv^[b] ψ₂ y) = deriv^[b] ψ₂ y * (v (x, y) *
          deriv^[a] ψ₁ x) from fun _ => by ring];
          rw [integral_const_mul, rect_ibp_1d (φ := fun s => v (s, y)) hx a ((hv.of_le
          (Nat.cast_le.mpr (by omega))).comp (contDiff_id.prodMk contDiff_const)) hψ₁ ho₁,
          integral_const_mul]; ring,
    integral_const_mul, ← integral_prod_symm (fun z : ℝ × ℝ => v z * (deriv^[a] ψ₁ z.1 * deriv^[b]
      ψ₂ z.2)) (hfi _ _ _ hv.continuous hc1 hc2), Measure.prod_restrict, pow_add]
  change (-1 : ℝ) ^ b * ((-1 : ℝ) ^ a * ∫ z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, _) = _; ring
private lemma aeEqOfLpTen {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤
    q) [Fact (1 ≤ ofReal p)] [Fact (1 ≤ ofReal q)] {F : Lp ℝ (ofReal p) μ} {G : Lp ℝ (ofReal q) μ}
    {Fn : ℕ → Lp ℝ (ofReal p) μ} {Gn : ℕ → Lp ℝ (ofReal q) μ} (hF : Tendsto Fn atTop (nhds F)) (hG :
    Tendsto Gn atTop (nhds G)) (hmid : ∀ n, (Fn n : ℝ × ℝ → ℝ) =ᵐ[μ] (Gn n : ℝ × ℝ → ℝ)) :
    (F : ℝ × ℝ → ℝ) =ᵐ[μ] (G : ℝ × ℝ → ℝ) := by
  have h1 : ∀ {r : ℝ}, 1 ≤ r → ∀ (H : Lp ℝ (ofReal r) μ),
      eLpNorm (H : ℝ × ℝ → ℝ) 1 μ ≤ μ univ ^ (1 - 1 / r) * ofReal ‖H‖ := fun {r} hr H => by
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ofReal r)
      (by simpa using ofReal_le_ofReal hr) (Lp.aestronglyMeasurable H)
    simpa [toReal_ofReal hr0.le, Lp.norm_def, ofReal_toReal (Lp.eLpNorm_ne_top H), mul_comm] using h
  have ht : ∀ {r : ℝ}, 1 ≤ r → [Fact (1 ≤ ofReal r)] → ∀ {A : Lp ℝ (ofReal r) μ} {An : ℕ → Lp ℝ
    (ofReal r) μ}, Tendsto An atTop (nhds A) → Tendsto (fun n => μ univ ^ (1 - 1 / r) * ofReal ‖An n
    - A‖) atTop (nhds 0) := fun {r} hr _ {A An} hA => by
    have h0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_iff_norm_sub_tendsto_zero.mp hA)
    simp only [ofReal_zero] at h0
    have hc : Tendsto (fun n => μ univ ^ (1 - 1 / r) * ofReal ‖An n - A‖) atTop (nhds (μ univ ^ (1 -
      1 / r) * 0)) := ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.rpow_ne_top_of_nonneg
      (by linarith [(div_le_one (zero_lt_one.trans_le hr)).mpr hr]) (measure_ne_top μ univ)))
    rwa [mul_zero] at hc
  have he0 : eLpNorm ((F : ℝ × ℝ → ℝ) - (G : ℝ × ℝ → ℝ)) 1 μ = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by
      rw [zero_add]
      obtain ⟨n, hn⟩ := (((by simpa using (ht hp hF).add (ht hq hG) :
        Tendsto _ atTop (nhds (0 : ℝ≥0∞)))).eventually (gt_mem_nhds hε)).exists
      have hdec : (F : ℝ × ℝ → ℝ) - (G : ℝ × ℝ → ℝ) =ᵐ[μ] ((F : ℝ × ℝ → ℝ) - (Fn n : ℝ × ℝ → ℝ)) +
        ((Gn n : ℝ × ℝ → ℝ) - (G : ℝ × ℝ → ℝ)) :=
        (hmid n).mono fun z hz => by simp [Pi.sub_apply, Pi.add_apply, hz]
      rw [eLpNorm_congr_ae hdec]
      refine (eLpNorm_add_le le_rfl).trans ((add_le_add
        ((eLpNorm_congr_ae (Lp.coeFn_sub F (Fn n)).symm).trans_le (h1 hp (F - Fn n)))
        ((eLpNorm_congr_ae (Lp.coeFn_sub (Gn n) G).symm).trans_le (h1 hq (Gn n - G)))).trans ?_)
      simpa only [norm_sub_rev F (Fn n), one_div, ← ofReal_norm] using hn.le) zero_le
  exact ((eLpNorm_eq_zero_iff one_ne_zero).mp he0).mono fun _ hz => sub_eq_zero.mp hz
private lemma exisHeaSpl (y₀ : ℝ) : ∃ H : ℕ → ℕ → ℝ → ℝ, (∀ m n, ContDiff ℝ (⊤ : ℕ∞) (H m n)) ∧ (∀ m
    j n, j ≤ m → deriv^[j] (H m n) = H (m - j) n) ∧ (∀ m n y {B : ℝ}, 0 ≤ B → |y - y₀| ≤ B → |H m n
    y| ≤ B ^ m) ∧ (∀ m y, y ≠ y₀ → Tendsto (fun n => H m n y) atTop
        (nhds (if y₀ < y then (y - y₀) ^ m / (m.factorial : ℝ) else 0))) := by
  obtain ⟨θ, hθc, hθ0, hθ1, hθ01, _, _⟩ := exists_smooth_step
  let H : ℕ → ℕ → ℝ → ℝ := fun m n => Nat.rec (fun y => θ (((n : ℝ) + 1) * (y - y₀))) (fun _ prev y
    => ∫ s in y₀..y, prev s) m
  have hcd : ∀ m n, ContDiff ℝ (⊤ : ℕ∞) (H m n) := fun m => by
    induction m with
    | zero => intro n; exact hθc.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    | succ m ih =>
      intro n; have hd : deriv (H (m + 1) n) = H m n := funext fun y => ((ih
        n).continuous.integral_hasStrictDerivAt y₀ y).hasDerivAt.deriv
      exact contDiff_infty.mpr fun j => ((contDiff_succ_iff_deriv (n := (j : ℕ∞))).mpr ⟨fun y =>
        ((ih n).continuous.integral_hasStrictDerivAt y₀ y).hasDerivAt.differentiableAt,
        by simp, by rw [hd]; exact contDiff_infty.mp (ih n) j⟩).of_le (Nat.cast_le.mpr j.le_succ)
  have hit : ∀ m j n, j ≤ m → deriv^[j] (H m n) = H (m - j) n := fun m j => by
    induction j generalizing m with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro n hj; rcases m with _ | m
      · omega
      · rw [iterate_succ_apply, show deriv (H (m + 1) n) = H m n from funext fun y => ((hcd m
          n).continuous.integral_hasStrictDerivAt y₀ y).hasDerivAt.deriv, ih m n (by omega),
          Nat.succ_sub_succ_eq_sub]
  have hbd : ∀ m n y {B : ℝ}, 0 ≤ B → |y - y₀| ≤ B → |H m n y| ≤ B ^ m := fun m => by
    induction m with
    | zero => intro n y _ _ _; simp [H, abs_of_nonneg (hθ01 _).1, (hθ01 _).2]
    | succ m ih =>
      intro n y B hB hyB; rw [← norm_eq_abs]
      refine ((norm_integral_le_of_norm_le_const fun s hs => ?_).trans (mul_le_mul_of_nonneg_left
        hyB (pow_nonneg hB m))).trans_eq (by ring)
      rw [norm_eq_abs]; refine ih n s hB (abs_le.mpr ?_)
      rcases mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [(abs_le.mp hyB).1], by linarith [(abs_le.mp hyB).2]⟩
  have hlm : ∀ m y, y ≠ y₀ → Tendsto (fun n => H m n y) atTop
      (nhds (if y₀ < y then (y - y₀) ^ m / (m.factorial : ℝ) else 0)) := fun m => by
    induction m with
    | zero =>
      intro y hy; simp only [H, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one]
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · rw [if_neg hlt.not_gt]; exact tendsto_const_nhds.congr fun n => (hθ0 _
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))).symm
      · rw [if_pos hgt]; obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - y₀))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => (hθ1 _ ?_).symm⟩)
        have hps : 0 < y - y₀ := sub_pos.mpr hgt
        exact (div_le_iff₀ hps).mp (hN.le.trans (by linarith [(Nat.cast_le (α := ℝ)).mpr hn]))
    | succ m ih =>
      intro y hy
      have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
        (a := y₀) (b := y) (bound := fun _ => |y - y₀| ^ m) (Eventually.of_forall fun n => (hcd m
        n).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun s hs => by
          rw [norm_eq_abs]; refine hbd m n s (abs_nonneg _) (abs_le.mpr ?_)
          rcases mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨by linarith [le_abs_self (y - y₀), neg_le_abs (y - y₀)],
              by linarith [le_abs_self (y - y₀), neg_le_abs (y - y₀)]⟩)
        intervalIntegrable_const
        ((mem_of_superset (compl_mem_ae_iff.mpr (by simp : volume ({y₀} : Set ℝ) = 0))
          fun s hs _ => ih s hs))
      have hval : (∫ s in y₀..y, if y₀ < s then (s - y₀) ^ m / (m.factorial : ℝ) else 0) =
          if y₀ < y then (y - y₀) ^ (m + 1) / ((m + 1).factorial : ℝ) else 0 := by
        rcases lt_or_gt_of_ne hy with hlt | hgt
        · rw [if_neg hlt.not_gt, integral_symm y y₀, integral_of_le hlt.le,
            setIntegral_eq_zero_of_forall_eq_zero fun s hs => if_neg (by linarith [hs.2]), neg_zero]
        · rw [if_pos hgt, show (∫ s in y₀..y, if y₀ < s then (s - y₀) ^ m / (m.factorial : ℝ) else
            0) = ∫ s in y₀..y, (s - y₀) ^ m / (m.factorial : ℝ) from
              intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => by
                rw [uIoc_of_le hgt.le] at hs; exact if_pos hs.1),
            integral_eq_sub_of_hasDerivAt (f := fun s => (s - y₀) ^ (m + 1) / ((m + 1).factorial :
              ℝ)) (f' := fun s => (s - y₀) ^ m / (m.factorial : ℝ)) (fun s _ => ((((hasDerivAt_id
              s).sub_const y₀).pow (m + 1)).div_const _).congr_deriv
                (by rw [Nat.factorial_succ]; push_cast; dsimp only [id_eq]
                    have : ((m : ℝ) + 1) ≠ 0 := by positivity
                    have : ((m.factorial : ℝ)) ≠ 0 := by positivity
                    field_simp))
              ((((continuous_id.sub continuous_const).pow m).div_const _).intervalIntegrable y₀ y)]
          simp
      rwa [hval] at hdom
  exact ⟨H, hcd, hit, hbd, hlm⟩
private lemma exists_tangential_jump_jet {ω : ℝ × ℝ → ℝ} (hω0 : ∀ z, 0 ≤ ω z) (hωi : Integrable ω)
    (d : ℕ) {q : ℝ} (hq : 1 ≤ q) [Fact (1 ≤ ofReal q)] (y₀ : ℝ) {r : ℝ} (hr : 0 < r) : ∃ w :
    weightedSobolevSpace ω d (ofReal q), ∀ᵐ z ∂(weightMeasure ω), z.2 ∈ Ioo (y₀ - r) (y₀ + r) → ((w
    : SobolevJet ω d (ofReal q)).ofLp ⟨(0, 0), Nat.zero_le d⟩ : ℝ × ℝ → ℝ) z =
          if y₀ < z.2 then (z.2 - y₀) ^ d / (d.factorial : ℝ) else 0 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq; let _ := hω0
  obtain ⟨H, hHd, hH_it, hHbd, hHlm⟩ := exisHeaSpl y₀
  obtain ⟨η, hηc, _, hηi, hηo⟩ := exists_smooth_plateau_bump y₀ (mul_pos two_pos hr)
  let B : ℝ := 4 * r + 1; have hη_b : ∀ i, ∃ M ≥ (0 : ℝ), ∀ y, |deriv^[i] η y| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (y₀ - B) (y₀ + B))
      (contDiff_iterate_deriv hηc i).continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (y₀ - B) (y₀ + B)
    · exact ((norm_eq_abs _).symm.trans_le (hM y hy)).trans (le_max_left _ _)
    · rw [iter2 isClosed_Icc (fun s hs => hηo s fun hm => hs
        ⟨by dsimp [B]; linarith [hm.1], by dsimp [B]; linarith [hm.2]⟩) i hy, abs_zero]
      exact le_max_right _ _
  choose Mη hMη0 hMη using hη_b
  let fk : ℕ → ℝ → ℝ := fun m y => if y₀ < y then (y - y₀) ^ m / (m.factorial : ℝ) else 0
  let g : ℕ → ℝ × ℝ → ℝ := fun n z => η z.2 * H d n z.2
  have hmp : ∀ n (α : MultiIndex d) z, mixedPartial (α.1.1, α.1.2) (g n) z = if (α.1.1 : ℕ) = 0 then
    ∑ i ∈ range ((α.1.2 : ℕ) + 1), ((α.1.2 : ℕ).choose i : ℝ) * deriv^[(α.1.2 : ℕ) - i] η z.2 * H (d
    - i) n z.2 else 0 :=
    fun n α z => by
      have := congrFun (mixedPartial_tensor α.1.1 α.1.2 (fun _ => (1 : ℝ)) (fun t => η t * H d n t))
        z
      simp only [one_mul] at this; dsimp only [g]; rw [this]
      by_cases ha : (α.1.1 : ℕ) = 0
      · rw [if_pos ha, ha, iterate_zero, id, one_mul, show (fun t => η t * H d n
          t) = η * H d n from rfl,
          congrFun (iterate_deriv_mul α.1.2 (contDiff_infty.mp hηc _) (contDiff_infty.mp (hHd d n)
            _)) z.2]
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        exact sum_congr rfl fun i hi => by
          rw [hH_it d i n (by have := Finset.mem_range.mp hi; have := α.2; omega), mul_assoc]
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero ha)
        rw [if_neg ha, hj, iterate_succ_apply, show deriv (fun _ : ℝ => (1 :
          ℝ)) = fun _ => 0 from funext fun t => deriv_const t 1, iter2 isClosed_empty (fun _ _ =>
          rfl) j (notMem_empty _), zero_mul]
  let W : MultiIndex d → ℝ × ℝ → ℝ := fun α z => if (α.1.1 : ℕ) = 0 then ∑ i ∈ range ((α.1.2 : ℕ) +
    1), ((α.1.2 : ℕ).choose i : ℝ) * deriv^[(α.1.2 : ℕ) - i] η z.2 * fk (d - i) z.2 else 0
  let Cα : MultiIndex d → ℝ := fun α => ∑ i ∈ range ((α.1.2 : ℕ) + 1), ((α.1.2 : ℕ).choose i : ℝ) *
    Mη ((α.1.2 : ℕ) - i) * B ^ (d - i)
  have hC0 : ∀ α, 0 ≤ Cα α := fun α => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg
    _) (hMη0 _)) (pow_nonneg (by dsimp [B]; positivity) _)
  have hη_supp : ∀ i y, |y - y₀| > B → deriv^[i] η y = 0 := fun i y hy => iter2 (s := Icc (y₀ - B)
    (y₀ + B)) isClosed_Icc (fun s hs => hηo s fun hm => hs ⟨by linarith [hm.1], by linarith [hm.2]⟩)
    i fun hm => hy.not_ge (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)
  have hgbd : ∀ n α z, |mixedPartial (α.1.1, α.1.2) (g n) z| ≤ Cα α := fun n α z => by
    rw [hmp]; split_ifs
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      by_cases hy : |z.2 - y₀| ≤ B
      · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hMη _ _) (Nat.cast_nonneg _)) (hHbd _ n z.2
          (by dsimp [B]; positivity) hy) (abs_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (hMη0 _))
      · rw [hη_supp _ z.2 (lt_of_not_ge hy), mul_zero, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMη0 _)) (pow_nonneg
          (by dsimp [B]; positivity) _)
    · rw [abs_zero]; exact hC0 α
  have hWbd : ∀ α z, |W α z| ≤ Cα α := fun α z => by
    dsimp only [W]; split_ifs
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      by_cases hy : |z.2 - y₀| ≤ B
      · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hMη _ _) (Nat.cast_nonneg _)) ?_ (abs_nonneg
          _) (mul_nonneg (Nat.cast_nonneg _) (hMη0 _))
        dsimp only [fk]; split_ifs with hlt
        · rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_pos.mpr hlt).le _) (Nat.cast_nonneg _))]
          exact (div_le_self (pow_nonneg (sub_pos.mpr hlt).le _) (Nat.one_le_cast.mpr
            (Nat.factorial_pos _))).trans (pow_le_pow_left₀ (sub_pos.mpr hlt).le ((le_abs_self
            _).trans hy) _)
        · rw [abs_zero]; exact pow_nonneg (by dsimp [B]; positivity) _
      · rw [hη_supp _ z.2 (lt_of_not_ge hy), mul_zero, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMη0 _)) (pow_nonneg
          (by dsimp [B]; positivity) _)
    · rw [abs_zero]; exact hC0 α
  have hfn' : IsFiniteMeasure (weightMeasure ω) := isFP0 hωi
  have hmem_bdd : ∀ {u : ℝ × ℝ → ℝ}, Measurable u → ∀ {C : ℝ}, 0 ≤ C → (∀ z, |u z| ≤ C) → MemLp u
    (ofReal q) (weightMeasure ω) := fun {u} hu {C} _ hbd => MemLp.of_bound hu.aestronglyMeasurable C
    (ae_of_all _ fun z => norm_eq_abs (u z) ▸ hbd z)
  have hgc : ∀ n, InSmoothSobolevCore ω d (ofReal q) (g n) := fun n => ⟨((hηc.mul (hHd d n)).comp
    contDiff_snd).of_le (WithTop.coe_le_coe.mpr le_top), fun α => hmem_bdd
    (contDiff_mixedPartial_infty _ _ ((hηc.mul (hHd d n)).comp contDiff_snd)).continuous.measurable
    (hC0 α) (hgbd n α)⟩
  have hWm : ∀ α, MemLp (W α) (ofReal q) (weightMeasure ω) := fun α => hmem_bdd (by
      dsimp only [W]; split_ifs
      · exact Finset.measurable_sum _ fun i _ => ((measurable_const.mul ((contDiff_iterate_deriv hηc
          _).continuous.measurable.comp measurable_snd)).mul ((Measurable.ite measurableSet_Ioi
          (((measurable_id.sub measurable_const).pow_const _).div_const _) measurable_const).comp
          measurable_snd))
      · exact measurable_const) (hC0 α) (hWbd α)
  have hy0n : weightMeasure ω {z | z.2 = y₀} = 0 := withDensity_absolutelyContinuous volume _ (by
      rw [show {z : ℝ × ℝ | z.2 = y₀} = univ ×ˢ ({y₀} : Set ℝ) from
        ext fun z => by simp, Measure.volume_eq_prod, Measure.prod_prod]; simp)
  let u : SobolevJet ω d (ofReal q) := WithLp.toLp _ fun α => (hWm α).toLp (W α)
  have htnd : ∀ α, Tendsto (fun n => (jetOfSmooth (g n) (hgc n)).ofLp α)
      atTop (nhds (u.ofLp α)) := fun α => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n => ∫ z, |mixedPartial (α.1.1, α.1.2) (g n) z - W α z| ^ q
      ∂weightMeasure ω) atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∫ _, (0 : ℝ) ∂weightMeasure ω by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 * Cα α) ^ q) (fun n =>
        ((((hgc n).2 α).sub (hWm α)).aestronglyMeasurable.norm.aemeasurable.pow_const
          q).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun z => by
          rw [norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) q)]
          exact rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (by
            linarith [hgbd n α z, hWbd α z])) hq0.le)
        (Eventually.mono (compl_mem_ae_iff.mpr hy0n) fun z hz => by
          have hp : Tendsto (fun n => mixedPartial (α.1.1, α.1.2) (g n) z)
              atTop (nhds (W α z)) := by
            simp_rw [hmp]; dsimp only [W]; split_ifs
            · exact tendsto_finsetSum _ fun i _ => (hHlm _ z.2 hz).const_mul _
            · exact tendsto_const_nhds
          simpa [zero_rpow hq0.ne'] using ((hp.sub_const (W α z)).norm).rpow_const (Or.inr hq0.le))
    have h2 : Tendsto (fun n => (∫ z, |mixedPartial (α.1.1, α.1.2) (g n) z - W α z| ^ q
        ∂weightMeasure ω) ^ (1 / q)) atTop (nhds 0) := by
      have h2 := h1.rpow_const (p := 1 / q) (Or.inr (one_div_nonneg.mpr hq0.le))
      rwa [zero_rpow (one_div_pos.mpr hq0).ne'] at h2
    refine h2.congr fun n => ?_
    have hae : (((jetOfSmooth (g n) (hgc n)).ofLp α - u.ofLp α : Lp ℝ _ _) : ℝ × ℝ → ℝ)
      =ᵐ[weightMeasure ω] fun z => mixedPartial (α.1.1, α.1.2) (g n) z - W α z := (Lp.coeFn_sub _
      _).trans ((MemLp.coeFn_toLp ((hgc n).2 α)).sub (MemLp.coeFn_toLp (hWm α)))
    have hsm : AEStronglyMeasurable (fun z => mixedPartial (α.1.1, α.1.2) (g n) z - W α z)
        (weightMeasure ω) := (((hgc n).2 α).sub (hWm α)).aestronglyMeasurable
    rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr
      hq0).ne' ofReal_ne_top hsm, toReal_ofReal hq0.le, ← toReal_rpow]; symm; congr 1
    have hni : Integrable (fun z => |mixedPartial (α.1.1, α.1.2) (g n) z - W α z| ^ q)
      (weightMeasure ω) := ((((hgc n).2 α).sub (hWm α)).integrable_norm_rpow (ofReal_pos.mpr
      hq0).ne' ofReal_ne_top).congr (ae_of_all _ fun z =>
      by simp [Pi.sub_apply, norm_eq_abs, toReal_ofReal hq0.le])
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _)
      q) hni.1]
    exact congrArg ENNReal.toReal (lintegral_congr_ae (ae_of_all _ fun z => by
      dsimp only; rw [enorm_eq_ofReal_abs, ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]))
  refine ⟨⟨u, (mem_weightedSobolevSpace_iff u).mpr (mem_closure_of_tendsto ((PiLp.continuous_toLp _
    _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr htnd)) (Eventually.of_forall fun n => ⟨g n,
    hgc n, rfl⟩))⟩, (MemLp.coeFn_toLp (hWm ⟨(0, 0), Nat.zero_le d⟩)).mono fun z hz hm => ?_⟩
  rw [hz]; simp [W, fk, hηi z.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩]
/-- Universal local `B_p` no-go theorem (all `k ≥ 1`, all `1 ≤ p, q < ∞`). -/
theorem not_admissibleWeightedSobolev_of_localBp {ω : ℝ × ℝ → ℝ} (hωm : Measurable ω) (hω0 : ∀ z, 0
    ≤ ω z) (hωp : ∀ᵐ z : ℝ × ℝ, 0 < ω z) {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    [Fact (1 ≤ ofReal p)] [Fact (1 ≤ ofReal q)] (hbp : HasLocalBpCondition ω p) :
    ¬AdmissibleWeightedSobolev ω k (ofReal p) (ofReal q) := by
  rintro ⟨hx_core, _, _, _, T, hT_ext, hT_surj⟩; have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq; have hωi : Integrable ω := by
    let α₁ : MultiIndex k := ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp; omega⟩
    have h1_mem : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) (ofReal p) (weightMeasure ω) := by
      have hm := hx_core.2 α₁
      rwa [show mixedPartial (α₁.1.1, α₁.1.2) (fun z : ℝ × ℝ => z.1) = fun _ => (1 : ℝ) from by
        ext z; simp [mixedPartial, partialX, α₁]] at hm
    have hlt : eLpNorm _ _ _ < ⊤ := h1_mem
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hp0).ne' ofReal_ne_top
      h1_mem.aestronglyMeasurable, toReal_ofReal hp0.le] at hlt
    have hfn' : (weightMeasure ω) univ < ⊤ := by
      simp only [enorm_one, ENNReal.one_rpow, lintegral_const, one_mul] at hlt; by_contra htop
      rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hlt
      exact lt_irrefl ⊤ hlt
    unfold weightMeasure at hfn'; rw [ withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hfn'
    refine ⟨hωm.aestronglyMeasurable, ?_⟩
    refine lt_of_eq_of_lt (lintegral_congr_ae (ae_of_all _ fun z => ?_)) hfn'
    dsimp only; rw [enorm_eq_ofReal_abs, abs_of_nonneg (hω0 z)]
  have hfin_μ : IsFiniteMeasure (weightMeasure ω) := ⟨by
      unfold weightMeasure; rw [ withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lt_of_le_of_lt (lintegral_mono fun z => by
        rw [enorm_eq_ofReal_abs, abs_of_nonneg (hω0 z)]) hωi.2⟩
  obtain ⟨x₁, x₂, y₁, y₂, hx12, hy12, hbp1, hbpgt⟩ := hbp
  obtain ⟨K, hK0, hL1⟩ := l1_bound_of_localBp_rect hωm hωp hp hbp1 hbpgt
  let Q : Set (ℝ × ℝ) := Ioo x₁ x₂ ×ˢ Ioo y₁ y₂
  have hQm : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  let y₀ : ℝ := (y₁ + y₂) / 2; let r : ℝ := (y₂ - y₁) / 8
  have hr : 0 < r := by dsimp only [r]; linarith
  obtain ⟨w, hw_ae⟩ := exists_tangential_jump_jet hω0 hωi (k - 1) hq y₀ hr
  obtain ⟨u, hTu⟩ := hT_surj w; let ix0 : MultiIndex k := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩
  let ixX : MultiIndex k := ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp; omega⟩
  let ixY : MultiIndex k := ⟨(⟨0, by omega⟩, ⟨k, by omega⟩), by simp⟩
  let ix0' : MultiIndex (k - 1) := ⟨(0, 0), Nat.zero_le _⟩
  have hic : ∀ (α : MultiIndex k) {Φ : ℝ × ℝ → ℝ}, Continuous Φ → Continuous fun U : SobolevJet ω k
    (ofReal p) => ∫ z in Q, (U.ofLp α : ℝ × ℝ → ℝ) z * Φ z := fun α {_} hΦ => (rectIntCon hωm hωp
    hK0 hL1 hΦ).comp (PiLp.continuous_apply _ _ α)
  have hwk : ∀ (α : MultiIndex k) {ψ₁ ψ₂ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ₁ → ContDiff ℝ (⊤ : ℕ∞) ψ₂ →
    (∀ x ∉ Ioo x₁ x₂, ψ₁ x = 0) → (∀ y ∉ Ioo y₁ y₂, ψ₂ y = 0) → ∫ z in Q, ((u : SobolevJet ω k
    (ofReal p)).ofLp α : ℝ × ℝ → ℝ) z * (ψ₁ z.1 * ψ₂ z.2) = (-1 : ℝ) ^ ((α.1.1 : ℕ) + (α.1.2 : ℕ)) *
    ∫ z in Q, ((u : SobolevJet ω k (ofReal p)).ofLp ix0 : ℝ × ℝ → ℝ) z *
            (deriv^[α.1.1] ψ₁ z.1 * deriv^[α.1.2] ψ₂ z.2) := fun α {_ _} h1 h2 o1 o2 => by
    refine closure_minimal ?_ (isClosed_eq (hic α ((h1.continuous.comp continuous_fst).mul
      (h2.continuous.comp continuous_snd))) (continuous_const.mul (hic ix0 (((contDiff_iterate_deriv
      h1 _).continuous.comp continuous_fst).mul ((contDiff_iterate_deriv h2 _).continuous.comp
      continuous_snd))))) ((mem_weightedSobolevSpace_iff _).mp u.2)
    rintro _ ⟨v, hv, rfl⟩
    have hca : ∀ β : MultiIndex k, ((jetOfSmooth v hv).ofLp β : ℝ × ℝ → ℝ) =ᵐ[volume] mixedPartial
      (β.1.1, β.1.2) v := fun β => by
      have h := MemLp.coeFn_toLp (hv.2 β); unfold weightMeasure at h
      rw [EventuallyEq, ae_withDensity_iff hωm.ennreal_ofReal] at h
      filter_upwards [h, hωp] with z hz hp; exact hz (ofReal_pos.mpr hp).ne'
    exact (setIntegral_congr_ae hQm ((hca α).mono fun z hz _ => congrArg (· * _) hz)).trans
      ((rect_ibp_2d hx12 hy12 α.1.1 α.1.2 (hv.1.of_le (Nat.cast_le.mpr α.2)) h1 h2 o1 o2).trans
      (congrArg _ (setIntegral_congr_ae hQm ((hca ix0).mono fun z hz _ => congrArg (· * _)
      hz)).symm))
  have hby : ∀ ψ₁ ψ₂ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ₁ → ContDiff ℝ (⊤ : ℕ∞) ψ₂ → (∀ x ∉ Ioo x₁ x₂, ψ₁
    x = 0) → (∀ y ∉ Ioo y₁ y₂, ψ₂ y = 0) → ∫ z in Q, ((u : SobolevJet ω k (ofReal p)).ofLp ixY : ℝ ×
    ℝ → ℝ) z * (deriv ψ₁ z.1 * ψ₂ z.2) = (-1 : ℝ) ^ k * ∫ z in Q, ((u : SobolevJet ω k (ofReal
    p)).ofLp ix0 : ℝ × ℝ → ℝ) z * (deriv ψ₁ z.1 * deriv^[k] ψ₂ z.2) := fun _ _ h1 h2 o1 o2 => by
    simpa [ixY] using hwk ixY (contDiff_iterate_deriv h1 1) h2 (fun _ => iter5 h1 o1 1) o2
  have hbx : ∀ ψ₁ ψ₂ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ₁ → ContDiff ℝ (⊤ : ℕ∞) ψ₂ → (∀ x ∉ Ioo x₁ x₂, ψ₁
    x = 0) → (∀ y ∉ Ioo y₁ y₂, ψ₂ y = 0) → ∫ z in Q, ((u : SobolevJet ω k (ofReal p)).ofLp ix0 : ℝ ×
    ℝ → ℝ) z * (deriv ψ₁ z.1 * deriv^[k] ψ₂ z.2) = -∫ z in Q, ((u : SobolevJet ω k (ofReal p)).ofLp
    ixX : ℝ × ℝ → ℝ) z * (ψ₁ z.1 * deriv^[k] ψ₂ z.2) := fun _ _ h1 h2 o1 o2 => by
    have h := hwk ixX h1 (contDiff_iterate_deriv h2 k) o1 (fun _ => iter5 h2 o2 k)
    simp only [ixX, Nat.add_zero, pow_one, iterate_one, iterate_zero, id, neg_one_mul] at h
    linarith
  have hua : ∀ n : ℕ, ∃ (v : ℝ × ℝ → ℝ) (hv : InSmoothSobolevCore ω k (ofReal p) v),
      dist (jetOfSmooth v hv) u.1 < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨_, ⟨v, hv, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp ((mem_weightedSobolevSpace_iff u.1).mp
      u.2) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨v, hv, by rwa [dist_comm]⟩
  choose vn hvn hvn_d using hua
  let un : ℕ → weightedSobolevSpace ω k (ofReal p) := fun n => ⟨jetOfSmooth (vn n) (hvn n),
    jetOfSmooth_mem (vn n) (hvn n)⟩
  have hun : Tendsto un atTop (nhds u) := Metric.tendsto_nhds.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); filter_upwards [eventually_ge_atTop N] with n hn
    exact (hvn_d n).trans ((one_div_lt (by positivity) hε).mpr
      (lt_of_lt_of_le hN (by linarith [Nat.cast_le (α := ℝ).mpr hn])))
  have hu₁_eq_w : ((u : SobolevJet ω k (ofReal p)).ofLp ixX : ℝ × ℝ → ℝ) =ᵐ[weightMeasure ω]
      ((T u : SobolevJet ω (k - 1) (ofReal q)).ofLp ix0' : ℝ × ℝ → ℝ) := by
    let _ : IsFiniteMeasure (weightMeasure ω) := isFP0 hωi
    exact aeEqOfLpTen hp hq (((PiLp.continuous_apply _ _ ixX).continuousAt.tendsto).comp
      (continuous_subtype_val.continuousAt.tendsto.comp hun)) (((PiLp.continuous_apply _ _
      ix0').continuousAt.tendsto).comp (continuous_subtype_val.continuousAt.tendsto.comp
      (T.continuous.continuousAt.tendsto.comp hun)))
      fun n => by
        obtain ⟨htv, hTe⟩ := hT_ext (vn n) (hvn n) (un n) rfl
        exact (MemLp.coeFn_toLp ((hvn n).2 ixX)).trans ((Lp.ext_iff.mp (congrArg (fun x => x.ofLp
          ix0') hTe)).trans (MemLp.coeFn_toLp (htv.2 ix0'))).symm
  rw [hTu] at hu₁_eq_w
  have hu₁_vol : ∀ᵐ z ∂(volume.restrict (Ioo x₁ x₂ ×ˢ Ioo (y₀ - r) (y₀ + r))), ((u : SobolevJet ω k
    (ofReal p)).ofLp ixX : ℝ × ℝ → ℝ) z =
        if y₀ < z.2 then (z.2 - y₀) ^ (k - 1) / ((k - 1).factorial : ℝ) else 0 := by
    have hco : ∀ᵐ z ∂(weightMeasure ω), z.2 ∈ Ioo (y₀ - r) (y₀ + r) → ((u : SobolevJet ω k (ofReal
      p)).ofLp ixX : ℝ × ℝ → ℝ) z =
          if y₀ < z.2 then (z.2 - y₀) ^ (k - 1) / ((k - 1).factorial : ℝ) else 0 := by
      filter_upwards [hu₁_eq_w, hw_ae] with z h1 h2 hzr; exact h1.trans (h2 hzr)
    unfold weightMeasure at hco; rw [ ae_withDensity_iff hωm.ennreal_ofReal] at hco
    filter_upwards [ae_restrict_of_ae hco, ae_restrict_of_ae hωp,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz hps hzm
    exact hz (ofReal_pos.mpr hps).ne' hzm.2
  exact false_of_jump_ibp hk hx12 hr (by dsimp only [y₀, r]; linarith)
    (by dsimp only [y₀, r]; linarith)
    (hL1 ((u : SobolevJet ω k (ofReal p)).ofLp ixY)).1
    (hL1 ((u : SobolevJet ω k (ofReal p)).ofLp ixX)).1
    hby hbx hu₁_vol
/-- Every continuous, everywhere strictly positive planar weight `ω : ℝ × ℝ → ℝ` satisfies. -/
lemma hasLocalBpCondition_of_continuous_pos {ω : ℝ × ℝ → ℝ} (hω_cont : Continuous ω) (hωp : ∀ z, 0 <
    ω z) (p : ℝ) :
    HasLocalBpCondition ω p := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩⟩
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hKc.exists_isMinOn hKne hω_cont.continuousOn
  have hc0 : 0 < ω z₀ := hωp z₀
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ K := prod_mono Ioo_subset_Icc_self
    Ioo_subset_Icc_self
  refine ⟨0, 1, 0, 1, zero_lt_one, zero_lt_one, fun _ => ⟨ω z₀, hc0, (ae_restrict_mem
    (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun z hz => hz₀_min (hsub hz)⟩, fun hp1 => ?_⟩
  have hle : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ofReal ((ω z) ^ (-1 / (p - 1))) ≤ ∫⁻ _ in Ioo
    (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ofReal ((ω z₀) ^ (-1 / (p - 1))) :=
    setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun z hz => ofReal_le_ofReal
      (rpow_le_rpow_of_nonpos hc0 (hz₀_min (hsub hz)) (div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (sub_pos.mpr hp1).le))
  refine lt_of_le_of_lt hle ?_; rw [setLIntegral_const]
  have hvol : (volume : Measure (ℝ × ℝ)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) < ⊤ := by
    change (volume.prod volume) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) < ⊤
    rw [Measure.prod_prod]; exact mul_lt_top (by simp) (by simp)
  exact mul_lt_top ofReal_lt_top hvol
/-- No continuous positive weight works (symmetric or asymmetric). -/
theorem not_admissibleWeightedSobolev_of_continuous_pos {ω : ℝ × ℝ → ℝ} (hω_cont : Continuous ω)
    (hωp : ∀ z, 0 < ω z) {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) [Fact (1 ≤ ofReal
    p)] [Fact (1 ≤ ofReal q)] : ¬AdmissibleWeightedSobolev ω k (ofReal p) (ofReal q) :=
  not_admissibleWeightedSobolev_of_localBp hω_cont.measurable (fun z => (hωp z).le) (ae_of_all _
    hωp) hk hp hq (hasLocalBpCondition_of_continuous_pos hω_cont hωp p)
/-- Failure of the planar Gaussian weight `exp(-(x² + y²))`. -/
theorem not_admissibleWeightedSobolev_gaussian {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤
    q) [Fact (1 ≤ ofReal p)] [Fact (1 ≤ ofReal q)] : ¬AdmissibleWeightedSobolev gaussianWeight k
    (ofReal p) (ofReal q) :=
  not_admissibleWeightedSobolev_of_continuous_pos (continuous_exp.comp ((continuous_fst.pow 2).add
    (continuous_snd.pow 2)).neg) gaussianWeight_pos hk hp hq
/-- Weak mixed partial derivative relation `∂_x^a ∂_y^b u = g` in the distributional sense. -/
def IsWeakMixedPartial (α : ℕ × ℕ) (u g : ℝ × ℝ → ℝ) : Prop := LocallyIntegrable u ∧
    LocallyIntegrable g ∧ ∀ (x₁ x₂ y₁ y₂ : ℝ) (ψ₁ ψ₂ : ℝ → ℝ), x₁ < x₂ → y₁ < y₂ → ContDiff ℝ (⊤ :
    ℕ∞) ψ₁ → ContDiff ℝ (⊤ : ℕ∞) ψ₂ → (∀ x ∉ Ioo x₁ x₂, ψ₁ x = 0) → (∀ y ∉ Ioo y₁ y₂, ψ₂ y = 0) → ∫
    z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, g z * (ψ₁ z.1 * ψ₂ z.2) = (-1 : ℝ) ^ (α.1 + α.2) * ∫ z in Ioo x₁ x₂
    ×ˢ Ioo y₁ y₂, u z * (deriv^[α.1] ψ₁ z.1 * deriv^[α.2] ψ₂ z.2)
/-- Membership in the classical weak-derivative weighted Sobolev space `W^{k,p}_weak(ℝ², ω)`. -/
def InWeakWeightedSobolev (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) (u : ℝ × ℝ → ℝ) : Prop := ∃ g :
    MultiIndex k → ℝ × ℝ → ℝ, g ⟨(0, 0), Nat.zero_le k⟩ = u ∧ ∀ α : MultiIndex k, IsWeakMixedPartial
    (α.1.1, α.1.2) u (g α) ∧ MemLp (g α) p (weightMeasure ω)
/-- Universal failure of classical weak-derivative spaces `W^{k,p}_weak(ℝ², ω)` (zero `B_p`. -/
theorem not_surjective_weakWeightedSobolev {ω : ℝ × ℝ → ℝ} (hω0 : ∀ z : ℝ × ℝ, 0 ≤ ω z) (hωi :
    Integrable ω) {k : ℕ} (hk : 1 ≤ k) (p q : ℝ≥0∞) : ∃ f : ℝ × ℝ → ℝ, InWeakWeightedSobolev ω (k -
    1) q f ∧ ¬∃ u : ℝ × ℝ → ℝ, InWeakWeightedSobolev ω k p u ∧ IsWeakMixedPartial (1, 0) u f := by
  let _ := hω0; have hfn' : IsFiniteMeasure (weightMeasure ω) := isFP0 hωi
  let fk : ℕ → ℝ → ℝ := fun m y => if 0 < y then y ^ m / (m.factorial : ℝ) else 0
  obtain ⟨H, hHd, hH_it, hHbd, hHlm⟩ := exisHeaSpl 0; simp only [sub_zero] at hHbd hHlm
  obtain ⟨β, hβc, hβb, hβi, hβo⟩ := exists_smooth_plateau_bump 0 (δ := 2) two_pos
  simp only [zero_sub, zero_add] at hβi hβo; let f : ℝ × ℝ → ℝ := fun z => β z.2 * fk (k - 1) z.2
  have hβ_b : ∀ i, ∃ M ≥ (0 : ℝ), ∀ y, |deriv^[i] β y| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-5 : ℝ) 5)
      (contDiff_iterate_deriv hβc i).continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (-5 : ℝ) 5
    · exact ((norm_eq_abs _).symm.trans_le (hM y hy)).trans (le_max_left _ _)
    · rw [iter2 isClosed_Icc (fun s hs => hβo s fun hm => hs
        ⟨by linarith [hm.1], by linarith [hm.2]⟩) i hy, abs_zero]; exact le_max_right _ _
  choose Mβ hM0' hMβ using hβ_b
  let g : ℕ × ℕ → ℝ × ℝ → ℝ := fun α z => if α.1 = 0 then ∑ i ∈ range (α.2 + 1), (α.2.choose i : ℝ)
    * deriv^[α.2 - i] β z.2 * fk (k - 1 - i) z.2 else 0
  refine ⟨f, ⟨fun α => g (α.1.1, α.1.2), funext fun z => by simp [g, f], fun α => ?_⟩, ?_⟩
  · let a := (α.1.1 : ℕ); let b := (α.1.2 : ℕ); have hb : b ≤ k - 1 := by have := α.2; omega
    let K : ℝ := ∑ i ∈ range (b + 1), (b.choose i : ℝ) * Mβ (b - i) * 5 ^ (k - 1 - i)
    have hK0 : 0 ≤ K := sum_nonneg fun i _ => by have := hM0' (b - i); positivity
    have hsp : ∀ i y, 5 < |y| → deriv^[i] β y = 0 := fun i y hy => iter2 (s := Icc (-5) 5)
      isClosed_Icc (fun s hs => hβo s fun hm => hs ⟨by linarith [hm.1], by linarith [hm.2]⟩) i
        fun hm => hy.not_ge (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)
    have hgb : ∀ z, |g (a, b) z| ≤ K := fun z => by
      dsimp only [g]; split_ifs
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        by_cases hy : |z.2| ≤ 5
        · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hMβ _ _) (Nat.cast_nonneg _)) ?_ (abs_nonneg
            _) (mul_nonneg (Nat.cast_nonneg _) (hM0' _))
          dsimp only [fk]; split_ifs with h0
          · rw [abs_of_nonneg (by positivity)]
            exact (div_le_self (pow_nonneg h0.le _) (Nat.one_le_cast.mpr (Nat.factorial_pos
              _))).trans (pow_le_pow_left₀ h0.le ((le_abs_self _).trans hy) _)
          · simp
        · rw [hsp _ z.2 (lt_of_not_ge hy), mul_zero, zero_mul, abs_zero]
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0' _)) (by positivity)
      · rw [abs_zero]; exact hK0
    have hgm : Measurable (g (a, b)) := by
      dsimp only [g]; split_ifs
      · exact Finset.measurable_sum _ fun i _ => ((measurable_const.mul ((contDiff_iterate_deriv hβc
          _).continuous.measurable.comp measurable_snd)).mul ((Measurable.ite measurableSet_Ioi
          ((measurable_id.pow_const _).div_const _) measurable_const).comp measurable_snd))
      · exact measurable_const
    have hlib : ∀ {w : ℝ × ℝ → ℝ} {C : ℝ}, Measurable w → (∀ z, |w z| ≤ C) → LocallyIntegrable w :=
      fun {w C} hwm hwb z => ⟨Ioo (z.1 - 1) (z.1 + 1) ×ˢ Ioo (z.2 - 1) (z.2 + 1), (isOpen_Ioo.prod
      isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        (integrableOn_const (C := C) (hs :=
          by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact (mul_lt_top measure_Ioo_lt_top
          measure_Ioo_lt_top).ne)).mono'
          hwm.aestronglyMeasurable.restrict (ae_of_all _ fun q => norm_eq_abs _ ▸ hwb q)⟩
    have hfm : Measurable f := (hβc.continuous.measurable.mul (Measurable.ite measurableSet_Ioi
      ((measurable_id.pow_const _).div_const _) measurable_const)).comp measurable_snd
    have hfb : ∀ z, |f z| ≤ Mβ 0 * 5 ^ (k - 1) := fun z => by
      dsimp only [f]; by_cases hy : |z.2| ≤ 5
      · rw [abs_mul]; refine mul_le_mul (hMβ 0 z.2) ?_ (abs_nonneg _) (hM0' 0)
        dsimp only [fk]; split_ifs with h0
        · rw [abs_of_nonneg (div_nonneg (pow_nonneg h0.le _) (Nat.cast_nonneg _))]
          exact (div_le_self (pow_nonneg h0.le _) (by exact_mod_cast Nat.factorial_pos _)).trans
            (pow_le_pow_left₀ h0.le (le_of_abs_le hy) _)
        · simp
      · have hz0 : β z.2 = 0 := hsp 0 z.2 (not_le.mp hy)
        rw [hz0, zero_mul, abs_zero]; have := hM0' 0; positivity
    refine ⟨⟨hlib hfm hfb, hlib hgm hgb, fun x₁ x₂ y₁ y₂ ψ₁ ψ₂ hx hy hψ₁ hψ₂ ho₁ ho₂ => ?_⟩,
      MemLp.of_bound hgm.aestronglyMeasurable K (ae_of_all _ fun z => norm_eq_abs _ ▸ hgb z)⟩
    let Q := Ioo x₁ x₂ ×ˢ Ioo y₁ y₂; let gn : ℕ → ℝ → ℝ := fun n y => β y * H (k - 1) n y
    have hgn_d : ∀ n y, deriv^[b] (gn n) y = ∑ i ∈ range (b + 1),
        (b.choose i : ℝ) * deriv^[b - i] β y * H (k - 1 - i) n y := fun n y => by
      rw [show gn n = β * H (k - 1) n from rfl, congrFun (iterate_deriv_mul b (contDiff_infty.mp hβc
        b) (contDiff_infty.mp (hHd (k - 1) n) b)) y]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      exact sum_congr rfl fun i hi => by
        rw [hH_it (k - 1) i n (by have := Finset.mem_range.mp hi; omega), mul_assoc]
    have hgn_b : ∀ n y, |deriv^[b] (gn n) y| ≤ K := fun n y => by
      rw [hgn_d]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      by_cases hy5 : |y| ≤ 5
      · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hMβ _ _) (Nat.cast_nonneg _)) (hHbd _ n y
          (by norm_num) hy5) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hM0' _))
      · rw [hsp _ y (lt_of_not_ge hy5), mul_zero, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0' _)) (by positivity)
    have hpr : ∀ u₁ u₂ : ℝ → ℝ, ∫ z in Q, u₁ z.1 * u₂ z.2 =
        (∫ x in Ioo x₁ x₂, u₁ x) * ∫ y in Ioo y₁ y₂, u₂ y := fun u₁ u₂ => by
      change ∫ z, _ ∂(volume.prod volume).restrict Q = _
      rw [← Measure.prod_restrict]; exact integral_prod_mul u₁ u₂
    have hstep : ∀ n, ∫ z in Q, (if a = 0 then deriv^[b] (gn n) z.2 else 0) * (ψ₁ z.1 * ψ₂ z.2) =
      (-1 : ℝ) ^ (a + b) * ∫ z in Q, gn n z.2 * (deriv^[a] ψ₁ z.1 * deriv^[b] ψ₂ z.2) := fun n =>
          by
      rw [setIntegral_congr_fun (s := Q) (measurableSet_Ioo.prod
        measurableSet_Ioo) fun z _ => show gn n z.2 * (deriv^[a] ψ₁ z.1 * deriv^[b] ψ₂ z.2) =
          deriv^[a] ψ₁ z.1 * (gn n z.2 * deriv^[b] ψ₂ z.2) by ring,
        hpr (deriv^[a] ψ₁) (fun y => gn n y * deriv^[b] ψ₂ y)]
      by_cases ha : a = 0
      · simp only [ha, if_true, zero_add, iterate_zero, id]
        rw [setIntegral_congr_fun (s := Q) (measurableSet_Ioo.prod
          measurableSet_Ioo) fun z _ => show deriv^[b] (gn n) z.2 * (ψ₁ z.1 * ψ₂ z.2) = ψ₁ z.1 *
          (deriv^[b] (gn n) z.2 * ψ₂ z.2) by ring, hpr ψ₁ (fun y => deriv^[b] (gn n) y * ψ₂ y),
          rect_ibp_1d hy b ((hβc.mul (hHd (k - 1) n)).of_le (WithTop.coe_le_coe.mpr le_top)) hψ₂
            ho₂]; ring
      · have hix := rect_ibp_1d hx a (φ := fun _ => (1 : ℝ)) contDiff_const hψ₁ ho₁
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero ha)
        simp only [one_mul, hj, iterate_succ_apply, show deriv (fun _ : ℝ => (1 :
          ℝ)) = 0 from funext fun t => deriv_const t 1] at hix
        have hz : ∀ t, deriv^[j] (0 : ℝ → ℝ) t = 0 := fun t => iter2 isClosed_empty (fun _ _ => rfl)
          j (notMem_empty t)
        simp only [hz, zero_mul, integral_zero] at hix
        have h0 : ∫ x in Ioo x₁ x₂, deriv^[a] ψ₁ x = 0 := by
          rw [← iterate_succ_apply, show j.succ = a from hj.symm] at hix
          exact (mul_eq_zero.mp hix.symm).resolve_left (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
        simp [ha, h0]
    have hnul : volume.restrict Q {z | z.2 = 0} = 0 := (Measure.restrict_apply_eq_zero'
      (measurableSet_Ioo.prod measurableSet_Ioo)).mpr (measure_mono_null (fun _ hz => mk_mem_prod
      (mem_univ _) (mem_singleton_iff.mpr hz.1))
      (by change (volume.prod volume) (univ ×ˢ ({(0 : ℝ)} : Set ℝ)) = 0; simp))
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc x₁
      x₂ ×ˢ Icc y₁ y₂) ((hψ₁.continuous.comp continuous_fst).mul (hψ₂.continuous.comp
      continuous_snd)).continuousOn
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc x₁
      x₂ ×ˢ Icc y₁ y₂) (((contDiff_iterate_deriv hψ₁ a).continuous.comp continuous_fst).mul
      ((contDiff_iterate_deriv hψ₂ b).continuous.comp continuous_snd)).continuousOn
    have hL : Tendsto (fun n => ∫ z in Q, (if a = 0 then deriv^[b] (gn n) z.2 else 0) * (ψ₁ z.1 * ψ₂
      z.2)) atTop (nhds (∫ z in Q, g (a, b) z * (ψ₁ z.1 * ψ₂ z.2))) :=
      tendsto_integral_of_dominated_convergence (fun _ => K * max M₁ 0) (fun n => by
          split_ifs
          · exact (((contDiff_iterate_deriv (hβc.mul (hHd (k - 1) n)) b).continuous.comp
              continuous_snd).mul ((hψ₁.continuous.comp continuous_fst).mul (hψ₂.continuous.comp
              continuous_snd))).aestronglyMeasurable.restrict
          · simp only [zero_mul]; exact aestronglyMeasurable_const)
        (integrableOn_const
          (by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact (mul_lt_top measure_Ioo_lt_top
                measure_Ioo_lt_top).ne))
        (fun n => (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun z hz => by
          rw [norm_mul]; refine mul_le_mul ?_ ((hM₁ z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self
            hz.2⟩).trans (le_max_left _ _)) (norm_nonneg _) hK0
          rw [norm_eq_abs]; split_ifs; exacts [hgn_b n z.2, by rwa [abs_zero]])
        (Eventually.mono (compl_mem_ae_iff.mpr hnul) fun z hz => by
          dsimp only [g]; split_ifs
          · simp_rw [hgn_d]; exact (tendsto_finsetSum _ fun i _ => (hHlm _ z.2 hz).const_mul
              _).mul_const _
          · exact tendsto_const_nhds)
    have hR : Tendsto (fun n => (-1 : ℝ) ^ (a + b) * ∫ z in Q, gn n z.2 * (deriv^[a] ψ₁ z.1 *
      deriv^[b] ψ₂ z.2)) atTop (nhds ((-1 : ℝ) ^ (a + b) * ∫ z in Q, f z * (deriv^[a] ψ₁ z.1 *
      deriv^[b] ψ₂ z.2))) := (tendsto_integral_of_dominated_convergence (fun _ => (Mβ 0 * 5 ^ (k -
      1)) * max M₂ 0) (fun n => ((((hβc.mul (hHd (k - 1) n)).continuous.comp continuous_snd).mul
      (((contDiff_iterate_deriv hψ₁ a).continuous.comp continuous_fst).mul ((contDiff_iterate_deriv
      hψ₂ b).continuous.comp continuous_snd)))).aestronglyMeasurable.restrict) (integrableOn_const
        (by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact (mul_lt_top measure_Ioo_lt_top
              measure_Ioo_lt_top).ne))
        (fun n => (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun z hz => by
          dsimp; rw [abs_mul]; refine mul_le_mul ?_ ((hM₂ z ⟨Ioo_subset_Icc_self hz.1,
            Ioo_subset_Icc_self hz.2⟩).trans (le_max_left _ _)) (abs_nonneg _) (mul_nonneg (hM0' 0)
            (by positivity))
          rw [abs_mul]
          by_cases hy5 : |z.2| ≤ 5
          · exact mul_le_mul (hMβ 0 z.2) (hHbd _ n z.2 (by norm_num) hy5) (abs_nonneg _) (hM0' 0)
          · rw [show β z.2 = 0 from hsp 0 z.2 (lt_of_not_ge hy5), abs_zero, zero_mul]; exact
              mul_nonneg (hM0' 0) (by positivity))
        (Eventually.mono (compl_mem_ae_iff.mpr hnul) fun z hz => ((hHlm _ z.2 hz).const_mul
          _).mul_const _)).const_mul _
    exact tendsto_nhds_unique hL (hR.congr fun n => (hstep n).symm)
  · rintro ⟨u, ⟨gu, hgu0, hgu⟩, hu1⟩
    have hcp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hsb : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 := prod_mono
      Ioo_subset_Icc_self Ioo_subset_Icc_self
    obtain ⟨huli, hfli, hib1⟩ := hu1
    obtain ⟨⟨_, hgk_li, hibk⟩, _⟩ := hgu ⟨(0, ⟨k, Nat.lt_succ_self k⟩), by simp⟩
    exact false_of_jump_ibp (k := k) (x₁ := 0) (x₂ := 1) (y₁ := -1) (y₂ := 1) (y₀ := 0) (r := 1 / 2)
      hk zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      ((hgk_li.integrableOn_isCompact hcp).mono_set hsb)
      ((hfli.integrableOn_isCompact hcp).mono_set hsb)
      (fun ψ₁ ψ₂ h1 h2 o1 o2 => by
        simpa [hgu0] using hibk 0 1 (-1) 1 (deriv ψ₁) ψ₂ zero_lt_one (by norm_num)
          (contDiff_iterate_deriv h1 1) h2 (fun _ => iter5 h1 o1 1) o2)
      (fun ψ₁ ψ₂ h1 h2 o1 o2 => by
        have h := hib1 0 1 (-1) 1 ψ₁ (deriv^[k] ψ₂) zero_lt_one (by norm_num)
          h1 (contDiff_iterate_deriv h2 k) o1 (fun _ => iter5 h2 o2 k)
        simp only [Nat.add_zero, pow_one, iterate_one, iterate_zero, id, neg_one_mul] at h
        linarith)
      ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun z hz => by
        dsimp only [f, fk]; simp [hβi z.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩])
/-- Constructive Kufner-Opic vanishing-derivative cutoffs from everywhere local. -/
lemma hasVanishingDerivativeCutoffs_one_of_lintegral_top {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀
    y, 0 < σ y) (hσi : Integrable σ) {p : ℝ} (hp : 1 < p) (hdiv : ∀ a b : ℝ, a < b → ∫⁻ y in Ioo a
    b, ofReal ((σ y) ^ (-1 / (p - 1))) = ⊤) :
    HasVanishingDerivativeCutoffs σ 1 p := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hstep : ∀ {u v δ : ℝ}, u < v → 0 < δ → ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ y ≤ u, ψ y =
    0) ∧ (∀ y ≥ v, ψ y = 1) ∧
        (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧ ∫ y, |deriv ψ y| ^ p * σ y < δ := fun {u v δ} huv hδ => by
    let η : ℝ := (v - u) / 4; have hη : 0 < η := by dsimp [η]; linarith
    let s : Set ℝ := Ioo (u + η) (v - η)
    have hne : s.Nonempty := ⟨(u + v) / 2, by dsimp [s, η]; linarith, by dsimp [s, η]; linarith⟩
    let g : ℕ → ℝ → ℝ := fun M t => s.indicator (fun y => min ((M : ℝ) + 1) (σ y ^ (-1 / (p - 1))))
      t
    have hgm : ∀ M, Measurable (g M) := fun M => (measurable_const.min (hσm.pow_const _)).indicator
      measurableSet_Ioo
    have hg0 : ∀ M t, 0 ≤ g M t := fun M t => indicator_nonneg (fun y _ => le_min (by positivity)
      (rpow_pos_of_pos (hσp y) _).le) t
    have hgb : ∀ M t, g M t ≤ (M : ℝ) + 1 := fun M t => by
      simp only [g, indicator_apply]; split_ifs <;> [exact min_le_left _ _; positivity]
    have hgi : ∀ M, Integrable (g M) := fun M => ((integrableOn_const (s := s) (hs :=
      measure_Ioo_lt_top.ne) (C := (M : ℝ) + 1)).integrable_indicator
        measurableSet_Ioo).mono' (hgm M).aestronglyMeasurable (ae_of_all _ fun t => by
        rw [norm_eq_abs, abs_of_nonneg (hg0 M t)]
        by_cases ht : t ∈ s
        · dsimp only [g]; rw [indicator_of_mem ht, indicator_of_mem ht]; exact min_le_left _ _
        · dsimp only [g]; rw [indicator_of_notMem ht, indicator_of_notMem ht])
    have hsp' : (⨆ M : ℕ, ofReal (∫ t, g M t)) = ⊤ := by
      simp_rw [ofReal_integral_eq_lintegral_ofReal (hgi _) (ae_of_all _ (hg0 _))]
      rw [← lintegral_iSup (fun M => (hgm M).ennreal_ofReal) (fun M N hMN t => ofReal_le_ofReal (by
            simp only [g, indicator_apply]; split_ifs
            · exact min_le_min_right _ (by linarith [Nat.cast_le (α := ℝ).mpr hMN])
            · rfl)),
        ← hdiv (u + η) (v - η) (by dsimp [η]; linarith), ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ s
      · dsimp only [g, s] at ht ⊢; simp_rw [indicator_of_mem ht]
        refine le_antisymm (iSup_le fun M => ofReal_le_ofReal (min_le_right (α := ℝ) _ _)) ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (σ t ^ (-1 / (p - 1)))
        exact le_iSup_of_le M (by rw [min_eq_right (by linarith)])
      · dsimp only [g, s] at ht ⊢; simp_rw [indicator_of_notMem ht, ofReal_zero, iSup_const]
    let K : ℝ := max 1 ((2 / δ) ^ (1 / (p - 1))); obtain ⟨M, hMK⟩ : ∃ M, K < ∫ t, g M t := by
      by_contra h
      have hle : (⨆ M : ℕ, ofReal (∫ t, g M t)) ≤ ofReal K := iSup_le fun M => ofReal_le_ofReal
        (not_lt.mp fun hlt => h ⟨M, hlt⟩)
      exact ofReal_ne_top (top_unique (hsp' ▸ hle))
    let J : ℝ := ∫ t, g M t
    have hJ0 : 0 < J := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans hMK
    let w : ℝ → ℝ := fun t => g M t / J; have hwi : Integrable w := (hgi M).div_const J
    have hw0 : ∀ t, 0 ≤ w t := fun t => div_nonneg (hg0 M t) hJ0.le
    have hwb : ∀ t, w t ≤ ((M : ℝ) + 1) / J := fun t => div_le_div_of_nonneg_right (hgb M t) hJ0.le
    have hw_en : ∫ y, |w y| ^ p * σ y < δ := by
      have hpt : ∀ y, |w y| ^ p * σ y ≤ J ^ (-p) * g M y := fun y => by
        rw [abs_of_nonneg (hw0 y)]; dsimp [w]
        rw [div_rpow (hg0 M y) hJ0.le, div_eq_mul_inv, ← rpow_neg hJ0.le, mul_assoc, mul_comm (g M y
          ^ p), mul_assoc]
        by_cases hy : y ∈ s
        · have hle : g M y ≤ σ y ^ (-1 / (p - 1)) := by
            simp only [g, indicator_of_mem hy]; exact min_le_right _ _
          have hgm0 : 0 < g M y := by
            simp only [g, indicator_of_mem hy]
            exact lt_min (by positivity) (rpow_pos_of_pos (hσp y) _)
          have h1 : g M y ^ (p - 1) * σ y ≤ 1 := by
            calc g M y ^ (p - 1) * σ y
                ≤ (σ y ^ (-1 / (p - 1))) ^ (p - 1) * σ y := mul_le_mul_of_nonneg_right (rpow_le_rpow
                  hgm0.le hle hp1.le) (hσp y).le
              _ = 1 := by
                  rw [← rpow_mul (hσp y).le, neg_div, neg_mul, one_div_mul_cancel hp1.ne',
                    rpow_neg_one, inv_mul_cancel₀ (hσp y).ne']
          have h2 : g M y ^ p * σ y ≤ g M y := by
            calc g M y ^ p * σ y = g M y * (g M y ^ (p - 1) * σ y) := by
                  rw [← mul_assoc, mul_comm (g M y), ← rpow_add_one hgm0.ne', sub_add_cancel]
              _ ≤ g M y * 1 := mul_le_mul_of_nonneg_left h1 hgm0.le
              _ = g M y := mul_one _
          rw [mul_comm (σ y)]; exact mul_le_mul_of_nonneg_left h2 (rpow_pos_of_pos hJ0 _).le
        · simp [g, indicator_of_notMem hy, zero_rpow hp0.ne']
      have hiw : Integrable (fun y => |w y| ^ p * σ y) := (hσi.const_mul ((((M : ℝ) + 1) / J) ^
        p)).mono' ((((hgm M).div_const J).norm.pow_const p).mul hσm).aestronglyMeasurable
          (ae_of_all _ fun y => by
            rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hσp y).le),
              abs_of_nonneg (hw0 y)]
            exact mul_le_mul_of_nonneg_right (rpow_le_rpow (hw0 y) (hwb y) hp0.le) (hσp y).le)
      have hJ_ub : J ^ (1 - p) < δ / 2 := by
        have h1 : (2 / δ) ^ (1 / (p - 1)) < J := (le_max_right _ _).trans_lt hMK
        have h2 := rpow_lt_rpow (by positivity) h1 hp1
        rw [← rpow_mul (by positivity), one_div_mul_cancel hp1.ne', rpow_one,
          div_lt_iff₀ hδ] at h2
        rw [show (1 : ℝ) - p = -(p - 1) by ring, rpow_neg hJ0.le,
          inv_lt_iff_one_lt_mul₀ (rpow_pos_of_pos hJ0 _)]
        linarith
      calc ∫ y, |w y| ^ p * σ y ≤ ∫ y, J ^ (-p) * g M y :=
            integral_mono hiw ((hgi M).const_mul _) hpt
        _ = J ^ (1 - p) := by
            rw [integral_const_mul, show ∫ y, g M y = J from rfl, ← rpow_add_one hJ0.ne',
              show -p + 1 = 1 - p by ring]
        _ < δ := by linarith
    let r : ℕ → ℝ := fun n => η / ((n : ℝ) + 1)
    have hr0 : ∀ n, 0 < r n := fun n => div_pos hη (by positivity)
    let φ : ℕ → ContDiffBump (0 : ℝ) := fun n => ⟨r n / 2, r n, half_pos (hr0 n), half_lt_self (hr0
      n)⟩
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let fn : ℕ → ℝ → ℝ := fun n => convolution ((φ n).normed volume) w L volume
    have hφc : ∀ n, Continuous ((φ n).normed volume) := fun n => ((φ n).contDiff_normed : ContDiff ℝ
      (⊤ : ℕ∞) _).continuous
    have hφi : ∀ n, Integrable ((φ n).normed volume) := fun n => (hφc
      n).integrable_of_hasCompactSupport (φ n).hasCompactSupport_normed
    have hfnc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fn n) := fun n => (φ
      n).hasCompactSupport_normed.contDiff_convolution_left L ((φ n).contDiff_normed : ContDiff ℝ (⊤
      : ℕ∞) _) hwi.locallyIntegrable
    have hfn0 : ∀ n y, 0 ≤ fn n y := fun n y => integral_nonneg fun t => mul_nonneg ((φ
      n).nonneg_normed t) (hw0 (y - t))
    have hfn_ub : ∀ n y, fn n y ≤ ((M : ℝ) + 1) / J := fun n y => by
      have hbd : ∀ t, (φ n).normed volume t * w (y - t) ≤ (φ n).normed volume t * (((M : ℝ) + 1) /
        J) := fun t => mul_le_mul_of_nonneg_left (hwb _) ((φ n).nonneg_normed t)
      calc fn n y ≤ ∫ t, (φ n).normed volume t * (((M : ℝ) + 1) / J) :=
            integral_mono (((hφi n).mul_const _).mono' (((hφc n).measurable.mul (((hgm M).div_const
              J).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
              (ae_of_all _ fun t => by
                change ‖(φ n).normed volume t * w (y - t)‖ ≤ _
                rw [norm_eq_abs, abs_of_nonneg (mul_nonneg ((φ n).nonneg_normed t) (hw0 _))]
                exact hbd t)) ((hφi n).mul_const _) hbd
        _ = ((M : ℝ) + 1) / J := by rw [integral_mul_const, (φ n).integral_normed, one_mul]
    have hft : ∀ n, ∀ y ∉ Ioo u v, fn n y = 0 := fun n y hy =>
      integral_eq_zero_of_ae (ae_of_all _ fun t => by
        by_cases ht : |t| < r n
        · have hr_le : r n ≤ η := div_le_self hη.le (by linarith [n.cast_nonneg (α := ℝ)])
          have hns : y - t ∉ s := fun hm => hy (by
            rw [abs_lt] at ht; dsimp [s] at hm; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩)
          simp [L, w, g, indicator_of_notMem hns]
        · have hnt : t ∉ support ((φ n).normed volume) := fun hm => ht (by
            simpa [(φ n).support_normed_eq, dist_eq] using hm)
          simp [L, notMem_support.mp hnt])
    have hae : ∀ᵐ y ∂volume, Tendsto (fun n => fn n y) atTop (nhds (w y)) :=
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
        (by simpa [φ, r, div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) _
            _).const_mul η)
        (Eventually.of_forall fun n => by dsimp [φ]; linarith [hr0 n])
        hwi.locallyIntegrable
    have htd : Tendsto (fun n => ∫ y, |fn n y| ^ p * σ y) atTop (nhds (∫ y, |w y| ^ p * σ y)) :=
      tendsto_integral_of_dominated_convergence (fun y => (((M : ℝ) + 1) / J) ^ p * σ y) (fun n =>
      ((((hfnc n).continuous.norm.measurable.pow_const p).mul hσm).aestronglyMeasurable))
      (hσi.const_mul _)
        (fun n => ae_of_all _ fun y => by
          rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hσp y).le),
            abs_of_nonneg (hfn0 n y)]
          exact mul_le_mul_of_nonneg_right (rpow_le_rpow (hfn0 n y) (hfn_ub n y) hp0.le) (hσp y).le)
        (hae.mono fun y hy => ((hy.norm.rpow_const (Or.inr hp0.le)).mul_const (σ y)))
    obtain ⟨n, hn⟩ := (htd.eventually (gt_mem_nhds hw_en)).exists
    have hfni : ∫ t in u..v, fn n t = 1 := by
      have hci : Integrable ((φ n).normed volume) := (hφc n).integrable_of_hasCompactSupport (φ
        n).hasCompactSupport_normed
      have h1 : ∫ y, fn n y = 1 := by
        simpa [fn, L, (φ n).integral_normed, w, integral_div, J, div_self hJ0.ne'] using
          integral_convolution L hci hwi
      rw [integral_of_le huv.le, ← h1, ← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun y => by
        by_cases hy : y ∈ Ioo u v
        · simp [indicator_of_mem (Ioo_subset_Ioc_self hy)]
        · simp [indicator_apply, hft n y hy])
    let ψ : ℝ → ℝ := fun y => ∫ t in u..y, fn n t
    have hdψ : ∀ y, HasDerivAt ψ (fn n y) y := fun y => (((hfnc
      n).continuous.integral_hasStrictDerivAt u y).hasDerivAt)
    have hd_eq : deriv ψ = fn n := funext fun y => (hdψ y).deriv
    have hψc : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_infty.mpr fun m =>
      ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr ⟨fun y => (hdψ y).differentiableAt, by simp,
        hd_eq ▸ (hfnc n).of_le (WithTop.coe_le_coe.mpr le_top)⟩).of_le (Nat.cast_le.mpr m.le_succ)
    have hψ0 : ∀ y ≤ u, ψ y = 0 := fun y hy => by
      dsimp [ψ]; rw [integral_symm y u, integral_of_le hy,
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => hft n t fun hm =>
        by linarith [hm.1, ht.2], neg_zero]
    have hψ1 : ∀ y ≥ v, ψ y = 1 := fun y hy => by
      dsimp [ψ]; rw [← integral_add_adjacent_intervals ((hfnc n).continuous.intervalIntegrable u
        v) ((hfnc n).continuous.intervalIntegrable v y), hfni, integral_of_le hy,
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => hft n t fun hm =>
        by linarith [hm.2, ht.1], add_zero]
    refine ⟨ψ, hψc, hψ0, hψ1, fun y => ?_, by rwa [hd_eq]⟩; rcases le_total y u with hy | hy
    · simp [hψ0 y hy]
    · rcases le_total v y with hyv | hyv
      · simp [hψ1 y hyv]
      · exact ⟨intervalIntegral.integral_nonneg hy fun t _ => hfn0 n t, hfni ▸
          intervalIntegral.integral_mono_interval le_rfl hy hyv (ae_of_all _ fun t => hfn0 n t)
          ((hfnc n).continuous.intervalIntegrable u v)⟩
  intro a b η ε hη h2η hε; have hδ : 0 < (ε / 2) / (2 : ℝ) ^ p := by positivity
  obtain ⟨ψ₁, h1_cd, h1_0, h1_1, h1_01, h1_en⟩ := hstep (show a < a + η by linarith) hδ
  obtain ⟨ψ₂, h2_cd, h2_0, h2_1, h2_01, h2_en⟩ := hstep (show b - η < b by linarith) hδ
  let χ : ℝ → ℝ := fun y => ψ₁ y * (1 - ψ₂ y)
  have hd_int : ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → (∀ y < a, φ y = 0) → (∀ y > b, φ y = 1) →
    Integrable (fun y => |deriv φ y| ^ p * σ y) :=
    fun {φ} hcd h0 h1 => by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (a - 1) (b + 1))
        (contDiff_iterate_deriv hcd 1).continuous.continuousOn
      refine (hσi.const_mul (max M 0 ^ p)).mono' ((((contDiff_iterate_deriv hcd
        1).continuous.norm.measurable.pow_const p).mul hσm).aestronglyMeasurable) (ae_of_all _ fun y
        => ?_)
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hσp y).le)]
      refine mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) ?_ hp0.le) (hσp y).le
      by_cases hy : y ∈ Icc (a - 1) (b + 1)
      · exact (norm_eq_abs _ ▸ hM y hy).trans (le_max_left _ _)
      · have hdz : deriv φ y = 0 := by
          rcases lt_or_ge y (a - 1) with hl | hr
          · exact (EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Iio.mem_nhds
              (by linarith : y < a)) h0)).trans (deriv_const y 0)
          · have hb1 : b < y := lt_of_not_ge fun h => hy ⟨hr, by linarith⟩
            exact (EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioi.mem_nhds hb1) h1)).trans
              (deriv_const y 1)
        rw [hdz, abs_zero]; exact le_max_right _ _
  refine ⟨χ, h1_cd.mul (contDiff_const.sub h2_cd), fun y hy => by
      by_cases h : y ≤ a
      · simp [χ, h1_0 y h]
      · simp [χ, h2_1 y (not_lt.mp fun h2 => hy ⟨not_le.mp h, h2⟩)],
    fun y => ⟨mul_nonneg (h1_01 y).1 (by linarith [(h2_01 y).2]),
      mul_le_one₀ (h1_01 y).2 (by linarith [(h2_01 y).2]) (by linarith [(h2_01 y).1])⟩,
    fun y hy => by simp [χ, h1_1 y hy.1, h2_0 y hy.2], fun r hr1 hrk => ?_⟩
  obtain rfl : r = 1 := by omega
  have h1i := hd_int h1_cd (fun y hy => h1_0 y hy.le) (fun y hy => h1_1 y (by linarith))
  have h2i := hd_int h2_cd (fun y hy => h2_0 y (by linarith)) (fun y hy => h2_1 y hy.le)
  have hpt : ∀ y, |deriv χ y| ^ p * σ y ≤
      (2 : ℝ) ^ p * (|deriv ψ₁ y| ^ p * σ y + |deriv ψ₂ y| ^ p * σ y) := fun y => by
    have hd : deriv χ y = deriv ψ₁ y * (1 - ψ₂ y) + ψ₁ y * (-deriv ψ₂ y) := (((h1_cd.differentiable
      (by simp) y).hasDerivAt).mul
        ((hasDerivAt_const y (1 : ℝ)).sub ((h2_cd.differentiable (by simp)
          y).hasDerivAt))).deriv.trans (by simp)
    have hab : |deriv χ y| ≤ 2 * max |deriv ψ₁ y| |deriv ψ₂ y| := by
      have h20 := (h2_01 y).1; have h21 := (h2_01 y).2
      have hb1 : |deriv ψ₁ y * (1 - ψ₂ y)| ≤ |deriv ψ₁ y| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h21)]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
      have hb2 : |ψ₁ y * (-deriv ψ₂ y)| ≤ |deriv ψ₂ y| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (h1_01 y).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (h1_01 y).2
      linarith [hd ▸ abs_add_le (deriv ψ₁ y * (1 - ψ₂ y)) (ψ₁ y * (-deriv ψ₂ y)),
        le_max_left |deriv ψ₁ y| |deriv ψ₂ y|, le_max_right |deriv ψ₁ y| |deriv ψ₂ y|]
    have hmx : max |deriv ψ₁ y| |deriv ψ₂ y| ^ p ≤ |deriv ψ₁ y| ^ p + |deriv ψ₂ y| ^ p := by
      rcases max_choice |deriv ψ₁ y| |deriv ψ₂ y| with h | h <;> rw [h] <;>
        [exact le_add_of_nonneg_right (by positivity); exact le_add_of_nonneg_left (by positivity)]
    calc |deriv χ y| ^ p * σ y
        ≤ (2 * max |deriv ψ₁ y| |deriv ψ₂ y|) ^ p * σ y := mul_le_mul_of_nonneg_right (rpow_le_rpow
          (abs_nonneg _) hab hp0.le) (hσp y).le
      _ ≤ (2 : ℝ) ^ p * (|deriv ψ₁ y| ^ p + |deriv ψ₂ y| ^ p) * σ y := by
          rw [mul_rpow zero_le_two (by positivity)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmx (by positivity))
            (hσp y).le
      _ = (2 : ℝ) ^ p * (|deriv ψ₁ y| ^ p * σ y + |deriv ψ₂ y| ^ p * σ y) := by ring
  calc ∫ y, |deriv^[1] χ y| ^ p * σ y
      ≤ ∫ y, (2 : ℝ) ^ p * (|deriv ψ₁ y| ^ p * σ y + |deriv ψ₂ y| ^ p * σ y) :=
        integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (by positivity) (hσp y).le)
          ((h1i.add h2i).const_mul _) (ae_of_all _ hpt)
    _ = (2 : ℝ) ^ p * ((∫ y, |deriv ψ₁ y| ^ p * σ y) + ∫ y, |deriv ψ₂ y| ^ p * σ y) := by
        rw [integral_const_mul, integral_add h1i h2i]
    _ < (2 : ℝ) ^ p * ((ε / 2) / (2 : ℝ) ^ p + (ε / 2) / (2 : ℝ) ^ p) := mul_lt_mul_of_pos_left
          (add_lt_add h1_en h2_en) (by positivity)
    _ = ε := by field_simp; ring
/-- Exact Kufner-Opic necessary and sufficient criterion for product weights. -/
theorem productWeight_admissible_iff {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) (hσi :
    Integrable σ) {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ofReal p)] (hyt : Integrable (fun y => |y| ^ p * σ
    y)) (het : Integrable (fun y => |rexp y| ^ p * σ y)) : AdmissibleWeightedSobolev (productWeight
    σ) 1 (ofReal p) (ofReal p) ↔ ∀ a b : ℝ, a < b →
        ∫⁻ y in Ioo a b, ofReal ((σ y) ^ (-1 / (p - 1))) = ⊤ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; constructor
  · intro hadm a b hab; by_contra hne
    have hlt : ∫⁻ y in Ioo a b, ofReal ((σ y) ^ (-1 / (p - 1))) < ⊤ := lt_top_iff_ne_top.mpr hne
    have hbp : HasLocalBpCondition (productWeight σ) p := by
      refine ⟨0, 1, a, b, zero_lt_one, hab, fun h1 => absurd h1 (by linarith), fun _ => ?_⟩
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hle : ∫⁻ z, ofReal ((productWeight σ z) ^ (-1 / (p - 1))) ∂((volume.restrict (Ioo (0 : ℝ)
        1)).prod (volume.restrict (Ioo a b))) ≤ ∫⁻ z, ofReal (rexp (1 / (p - 1))) * ofReal ((σ z.2)
        ^ (-1 / (p - 1)))
          ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))) := by
        refine lintegral_mono_ae ?_
        have hmem : ∀ᵐ z ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo a b))),
            z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b := by
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        filter_upwards [hmem] with z hz; dsimp only [productWeight]
        rw [mul_rpow (exp_pos _).le (hσp z.2).le, ofReal_mul (rpow_pos_of_pos (exp_pos _) _).le,
          rpow_def_of_pos (exp_pos _), log_exp]
        refine mul_le_mul_left (ofReal_le_ofReal (exp_le_exp.mpr ?_)) _
        have hx2 : z.1 ^ 2 ≤ 1 := by nlinarith only [hz.1.1, hz.1.2]
        rw [show -z.1 ^ 2 * (-1 / (p - 1)) = z.1 ^ 2 / (p - 1) by ring]
        exact div_le_div_of_nonneg_right hx2 hp1.le
      refine lt_of_le_of_lt hle ?_
      rw [lintegral_prod_mul measurable_const.aemeasurable (hσm.pow_const
        _).ennreal_ofReal.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply, MeasurableSet.univ, univ_inter,
        volume_Ioo, sub_zero, ofReal_one, mul_one]
      exact mul_lt_top ofReal_lt_top hlt
    exact not_admissibleWeightedSobolev_of_localBp ((continuous_exp.measurable.comp
      (measurable_fst.pow_const 2).neg).mul (hσm.comp measurable_snd)) (fun z => mul_nonneg (exp_pos
      _).le (hσp z.2).le) (ae_of_all _ fun z => mul_pos (exp_pos _) (hσp z.2)) le_rfl hp.le hp.le
      hbp hadm
  · intro hdiv
    obtain ⟨hx, hex, hy, hey⟩ := generators_inSmoothSobolevCore_productWeight hσm hσp hσi 1 hp.le
      hyt het
    obtain ⟨_, R, hTR, _⟩ := productWeight_rightInverse_of_cutoffs hσm hσp hσi (k := 1) le_rfl hp.le
      (hardy_expPower_lp_mem one_le_two hp.le) (hasVanishingDerivativeCutoffs_one_of_lintegral_top
      hσm hσp hσi hp hdiv)
    exact ⟨hx, hex, hy, hey, partialXOperator (productWeight σ) le_rfl (ofReal p),
      partialXOperator_extends _ le_rfl _, fun w => ⟨R w, congrArg (fun L => L w) hTR⟩⟩
/-- Complete `q`-exponent trichotomy for product weights `ω(x, y) = exp(-x²) σ(y)` (every. -/
theorem productWeight_exponent_trichotomy {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) (hσi
    : Integrable σ) {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) [Fact (1 ≤ ofReal p)]
    [Fact (1 ≤ ofReal q)] : (p < q → ¬∃ T : weightedSobolevSpace (productWeight σ) k (ofReal p)
    →L[ℝ] weightedSobolevSpace (productWeight σ) (k - 1) (ofReal q), ExtendsPartialX (productWeight
    σ) k (ofReal p) (ofReal q) T) ∧ (q < p → (∃! T : weightedSobolevSpace (productWeight σ) k
    (ofReal p) →L[ℝ] weightedSobolevSpace (productWeight σ) (k - 1) (ofReal q), ExtendsPartialX
    (productWeight σ) k (ofReal p) (ofReal q) T) ∧ ∀ T : weightedSobolevSpace (productWeight σ) k
    (ofReal p) →L[ℝ] weightedSobolevSpace (productWeight σ) (k - 1) (ofReal q), ExtendsPartialX
    (productWeight σ) k (ofReal p) (ofReal q) T → ¬Surjective T) := by
  let ω := productWeight σ; have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hωm : Measurable ω := (continuous_exp.measurable.comp (measurable_fst.pow_const 2).neg).mul
    (hσm.comp measurable_snd)
  have hωp : ∀ z, 0 < ω z := fun z => mul_pos (exp_pos _) (hσp z.2)
  have hg0 : Integrable (fun x : ℝ => rexp (-x ^ 2)) :=
    (integrable_expPowerWeight two_pos).congr (ae_of_all _ fun x => by
      change expPowerWeight 2 x = _; rw [expPowerWeight, rpow_two, sq_abs])
  have hωi : Integrable ω := hg0.mul_prod hσi; have hIσ_pos : 0 < ∫ y, σ y :=
    (integral_pos_iff_support_of_nonneg (fun y => (hσp y).le) hσi).mpr (by
      rw [show support σ = univ from eq_univ_of_forall fun y => (hσp y).ne']; simp)
  have hfn' : IsFiniteMeasure (weightMeasure ω) := ⟨by
    unfold weightMeasure; rw [ withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun z => by
      rw [enorm_eq_ofReal_abs, abs_of_pos (hωp z)]) hωi.2⟩
  refine ⟨fun hpq ⟨T, hT⟩ => ?_, fun hqp => ⟨?_, fun T hT hsj => ?_⟩⟩
  · let J : ℝ := (∫ x : ℝ, rexp (-x ^ 2)) * ∫ y, σ y
    have hJp : 0 < J := mul_pos (itlPs (fun _ => exp_pos _) hg0) hIσ_pos; let c : ℝ := (q - p) / 4
    have hcp : 0 < c := by dsimp [c]; linarith
    let K : ℝ := (‖T‖ + 1) * ((k + 1 : ℕ) : ℝ) ^ (1 / p) * J ^ (1 / p - 1 / q)
    have hKp : 0 < K := mul_pos (mul_pos (by linarith [norm_nonneg T]) (by positivity))
      (rpow_pos_of_pos hJp _)
    have hbd : ∀ t : ℝ, 1 ≤ t → rexp (c * t ^ 2) ≤ K * t ^ k := fun t ht1 => by
      have ht : 0 < t := zero_lt_one.trans_le ht1
      obtain ⟨_, _, _, _, hvk, hnk⟩ := expLinJet hσm hσp hσi k hp ht.le
      obtain ⟨_, _, _, _, hvk1, hnk1⟩ := expLinJet hσm hσp hσi (k - 1) hq ht.le
      let u : weightedSobolevSpace ω k (ofReal p) := ⟨jetOfSmooth _ hvk, jetOfSmooth_mem _ hvk⟩
      have hdx : partialX (fun z : ℝ × ℝ => rexp (t * z.1)) = t • fun z => rexp (t * z.1) := by
        ext z; exact (((hasDerivAt_id z.1).const_mul t).exp).deriv.trans (by simp [id_eq, mul_comm])
      obtain ⟨hpx, hTu⟩ := hT _ hvk u rfl; have hTeq : (T u).1 = t • jetOfSmooth _ hvk1 := by
        rw [hTu, ← jetOfSmooth_smul]; exact PiLp.ext fun α => Lp.ext_iff.mpr ((MemLp.coeFn_toLp
          (hpx.2 α)).trans ((EventuallyEq.of_eq (by rw [hdx])).trans
            (MemLp.coeFn_toLp ((inSmoothSobolevCore_smul t hvk1).2 α)).symm))
      have hlo : rexp (q * t ^ 2 / 4) * J ^ (1 / q) ≤ ‖T u‖ := by
        have h2 : rexp ((q * t / 2) ^ 2) * J ≤ ‖jetOfSmooth _ hvk1‖ ^ q := by
          rw [hnk1, mul_assoc (rexp _)]
          exact le_mul_of_one_le_left (by positivity) (by
            simpa using single_le_sum (f := fun a : ℕ => (t ^ a) ^ q) (fun _ _ => by positivity)
              (Finset.mem_range.mpr (Nat.succ_pos _)))
        have h3 := rpow_le_rpow (by positivity) h2 (one_div_nonneg.mpr hq0.le)
        rw [one_div, rpow_rpow_inv (norm_nonneg _) hq0.ne', mul_rpow (exp_pos _).le hJp.le,
          ← exp_mul, show (q * t / 2) ^ 2 * q⁻¹ = q * t ^ 2 / 4
          by field_simp [hq0.ne']; ring, ← one_div] at h3
        change _ ≤ ‖(T u).1‖; rw [hTeq, norm_smul, norm_eq_abs, abs_of_pos ht]
        exact h3.trans (le_mul_of_one_le_left (norm_nonneg _) ht1)
      have hhi : ‖u‖ ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / p) * t ^ k *
          (rexp (p * t ^ 2 / 4) * J ^ (1 / p)) := by
        have h1 : ∑ a ∈ range (k + 1), (t ^ a) ^ p ≤ ((k + 1 : ℕ) : ℝ) * (t ^ k) ^ p := by
          simpa using sum_le_card_nsmul (range (k + 1)) _ ((t ^ k) ^ p) fun a ha =>
            rpow_le_rpow (by positivity) (pow_le_pow_right₀ ht1
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))) hp0.le
        have h3 := rpow_le_rpow (by positivity)
          (show ‖u‖ ^ p ≤ ((k + 1 : ℕ) : ℝ) * (t ^ k) ^ p * (rexp ((p * t / 2) ^ 2) * J) by
            change ‖jetOfSmooth _ hvk‖ ^ p ≤ _; rw [hnk, mul_assoc (rexp _)]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)) (one_div_nonneg.mpr hp0.le)
        rwa [one_div, rpow_rpow_inv (norm_nonneg u) hp0.ne',
          mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
          rpow_rpow_inv (by positivity) hp0.ne', mul_rpow (exp_pos _).le hJp.le,
          ← exp_mul, show (p * t / 2) ^ 2 * p⁻¹ = p * t ^ 2 / 4 by field_simp [hp0.ne']; ring,
          ← one_div] at h3
      have hco : rexp (q * t ^ 2 / 4) * J ^ (1 / q) ≤ (‖T‖ + 1) * (((k + 1 : ℕ) : ℝ) ^ (1 / p) * t ^
        k * (rexp (p * t ^ 2 / 4) * J ^ (1 / p))) := (hlo.trans (T.le_opNorm u)).trans (mul_le_mul
        (by linarith) hhi (norm_nonneg u)
          (by linarith [norm_nonneg T]))
      have hm := mul_le_mul_of_nonneg_right hco (mul_nonneg (exp_pos (-p * t ^ 2 / 4)).le
        (rpow_pos_of_pos hJp (-1 / q)).le)
      have he1 : rexp (q * t ^ 2 / 4) * rexp (-p * t ^ 2 / 4) = rexp (c * t ^ 2) := by
        rw [← exp_add]; congr 1; dsimp [c]; ring
      have he2 : rexp (p * t ^ 2 / 4) * rexp (-p * t ^ 2 / 4) = 1 := by
        rw [← exp_add, show p * t ^ 2 / 4 + -p * t ^ 2 / 4 = 0 by ring, exp_zero]
      have hj1 : J ^ (1 / q) * J ^ (-1 / q) = 1 := by
        rw [← rpow_add hJp, neg_div, add_neg_cancel, rpow_zero]
      have hj2 : J ^ (1 / p) * J ^ (-1 / q) = J ^ (1 / p - 1 / q) := by
        rw [← rpow_add hJp]; congr 1; ring
      calc rexp (c * t ^ 2) = (rexp (q * t ^ 2 / 4) * rexp (-p * t ^ 2 / 4)) *
            (J ^ (1 / q) * J ^ (-1 / q)) := by rw [he1, hj1, mul_one]
        _ = (rexp (q * t ^ 2 / 4) * J ^ (1 / q)) * (rexp (-p * t ^ 2 / 4) * J ^ (-1 / q)) := by ring
        _ ≤ _ := hm
        _ = K * t ^ k := by
            dsimp only [K]; rw [← hj2]
            calc _ = (‖T‖ + 1) * ((k + 1 : ℕ) : ℝ) ^ (1 / p) * (J ^ (1 / p) * J ^ (-1 / q)) *
                t ^ k * (rexp (p * t ^ 2 / 4) * rexp (-p * t ^ 2 / 4)) := by ring
              _ = _ := by rw [he2, mul_one]
    let t : ℝ := max 1 ((K * ((k + 1).factorial : ℝ) + 1) / c ^ (k + 1))
    have ht1 : 1 ≤ t := le_max_left _ _
    have hpow := (sum_le_exp_of_nonneg (mul_nonneg hcp.le (sq_nonneg t)) (k + 2))
    have hterm : (c * t ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ rexp (c * t ^ 2) :=
      (single_le_sum (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))).trans hpow
    have hgt : K * t ^ k < (c * t ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [lt_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_pow, ← pow_mul]
      have htk : t ^ k * t ≤ t ^ (2 * (k + 1)) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ ht1 (by omega)
      have hct : K * ((k + 1).factorial : ℝ) < c ^ (k + 1) * t := by
        have : (K * ((k + 1).factorial : ℝ) + 1) / c ^ (k + 1) ≤ t := le_max_right _ _
        have := (div_le_iff₀ (pow_pos hcp _)).mp this; linarith
      calc K * t ^ k * ((k + 1).factorial : ℝ) = (K * ((k + 1).factorial : ℝ)) * t ^ k := by ring
        _ < (c ^ (k + 1) * t) * t ^ k := mul_lt_mul_of_pos_right hct (pow_pos (zero_lt_one.trans_le
              ht1) k)
        _ = c ^ (k + 1) * (t ^ k * t) := by ring
        _ ≤ c ^ (k + 1) * t ^ (2 * (k + 1)) := mul_le_mul_of_nonneg_left htk (by positivity)
    linarith [hbd t ht1]
  · -- Regime 1 ≤ q < p, existence & uniqueness via finite-measure Holder inclusion!
    let μ := weightMeasure ω; let Cμ : ℝ := ((μ univ) ^ (1 / q - 1 / p)).toReal
    have hexp_nn : 0 ≤ 1 / q - 1 / p := sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hqp.le)
    have hCμ_nn : 0 ≤ Cμ := toReal_nonneg
    have hl₁ : ∀ F : Lp ℝ (ofReal p) μ, MemLp (F : ℝ × ℝ → ℝ) (ofReal q) μ ∧ eLpNorm (F : ℝ × ℝ → ℝ)
      (ofReal q) μ ≤ (μ univ) ^ (1 / q - 1 / p) * eLpNorm (F : ℝ × ℝ → ℝ) (ofReal p) μ :=
      fun F => by
        have hqp' : ofReal q ≤ ofReal p := ofReal_le_ofReal hqp.le
        have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp' (Lp.aestronglyMeasurable F)
        rw [toReal_ofReal hq0.le, toReal_ofReal hp0.le, mul_comm] at hle
        exact ⟨(Lp.memLp F).mono_exponent hqp', hle⟩
    let embLp : Lp ℝ (ofReal p) μ →L[ℝ] Lp ℝ (ofReal q) μ := LinearMap.mkContinuous
        { toFun := fun F => (hl₁ F).1.toLp F
          map_add' := fun F G => by
            rw [Lp.ext_iff]
            exact (MemLp.coeFn_toLp _).trans ((Lp.coeFn_add F G).trans ((Lp.coeFn_add _ _).trans
              ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm)
          map_smul' := fun c F => by
            rw [Lp.ext_iff]
            exact (MemLp.coeFn_toLp _).trans ((Lp.coeFn_smul c F).trans ((Lp.coeFn_smul c _).trans
              ((MemLp.coeFn_toLp _).const_smul c)).symm) }
        Cμ
        (fun F => by
          rw [Lp.norm_def, Lp.norm_def]
          change (eLpNorm (((hl₁ F).1.toLp F) : ℝ × ℝ → ℝ) _ _).toReal ≤ _
          rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
          have hce : (μ univ) ^ (1 / q - 1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hexp_nn
            (measure_ne_top μ univ)
          have htr := (toReal_le_toReal (hl₁ F).1.ne (mul_ne_top hce (Lp.eLpNorm_ne_top F))).mpr
            (hl₁ F).2
          rwa [toReal_mul] at htr)
    let Kjet : ℝ := Cμ * (Fintype.card (MultiIndex (k - 1)) : ℝ) ^ (1 / q)
    let embJet : SobolevJet ω (k - 1) (ofReal p) →L[ℝ] SobolevJet ω (k - 1) (ofReal q) :=
      LinearMap.mkContinuous
        { toFun := fun U => WithLp.toLp (ofReal q) fun β => embLp (U.ofLp β)
          map_add' := fun U V => by apply PiLp.ext; intro β; exact embLp.map_add _ _
          map_smul' := fun c U => by apply PiLp.ext; intro β; exact embLp.map_smul c _ }
        Kjet
        (fun U => by
          rw [PiLp.norm_eq_sum (by rw [toReal_ofReal hq0.le]; exact hq0),
            toReal_ofReal hq0.le]
          have hsum : ∑ β : MultiIndex (k - 1), ‖embLp (U.ofLp β)‖ ^ q ≤
              (Fintype.card (MultiIndex (k - 1)) : ℝ) * (Cμ * ‖U‖) ^ q := by
            rw [← card_univ, ← nsmul_eq_mul]
            refine sum_le_card_nsmul _ _ _ fun β _ => rpow_le_rpow (norm_nonneg _) ((embLp.le_opNorm
              _).trans ((mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hCμ_nn _)
              (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le U β) hCμ_nn)))
              hq0.le
          exact (rpow_le_rpow (sum_nonneg fun _ _ =>
            rpow_nonneg (norm_nonneg _) q) hsum (one_div_nonneg.mpr hq0.le)).trans_eq (by
              rw [mul_rpow (Nat.cast_nonneg _) (by positivity), one_div,
                rpow_rpow_inv (by positivity) hq0.ne', ← one_div]
              dsimp only [Kjet]; ring))
    have hemb_jet : ∀ {g : ℝ × ℝ → ℝ} (hg : InSmoothSobolevCore ω (k - 1) (ofReal p) g), ∃ hgq :
      InSmoothSobolevCore ω (k - 1) (ofReal q) g,
          embJet (jetOfSmooth g hg) = jetOfSmooth g hgq := fun {g} hg => by
      refine ⟨⟨hg.1, fun β => (hg.2 β).mono_exponent (ofReal_le_ofReal hqp.le)⟩, ?_⟩
      apply PiLp.ext; intro β; rw [Lp.ext_iff]; change (((hl₁ _).1.toLp _) : ℝ × ℝ → ℝ) =ᵐ[μ] _
      exact (MemLp.coeFn_toLp (hl₁ ((jetOfSmooth g hg).ofLp β)).1).trans ((MemLp.coeFn_toLp (hg.2
        β)).trans (MemLp.coeFn_toLp ((hg.2 β).mono_exponent (ofReal_le_ofReal hqp.le))).symm)
    have hemb_maps : ∀ U ∈ weightedSobolevSpace ω (k - 1) (ofReal p),
        embJet U ∈ weightedSobolevSpace ω (k - 1) (ofReal q) := fun U hU => by
      rw [mem_weightedSobolevSpace_iff] at hU ⊢
      refine closure_minimal ?_ (isClosed_closure.preimage embJet.continuous) hU
      rintro _ ⟨g, hg, rfl⟩; obtain ⟨hgq, heq⟩ := hemb_jet hg; exact subset_closure ⟨g, hgq, heq⟩
    let embW : weightedSobolevSpace ω (k - 1) (ofReal p) →L[ℝ] weightedSobolevSpace ω (k - 1)
      (ofReal q) := (embJet.comp (weightedSobolevSpace ω (k - 1) (ofReal p)).subtypeL).codRestrict
      (weightedSobolevSpace ω (k - 1) (ofReal q)) fun u => hemb_maps u.1 u.2
    let Tpq := embW.comp (partialXOperator ω hk (ofReal p))
    have hTpq : ExtendsPartialX ω k (ofReal p) (ofReal q) Tpq := by
      intro v hv u hu; obtain ⟨hgq, heq⟩ := hemb_jet (inSmoothSobolevCore_partialX hk hv)
      refine ⟨hgq, ?_⟩; change embJet (ambientPartialX ω hk (ofReal p) u.1) = _
      rw [hu, ambientPartialX_jetOfSmooth hk hv, heq]
    exact ⟨Tpq, hTpq, fun T' hT' => extendsPartialX_unique hT' hTpq⟩
  · -- Regime 1 ≤ q < p, non-surjectivity: test w(x, y) = exp(β x²) with 1/p < β < 1/q!
    let β : ℝ := (1 / p + 1 / q) / 2; have hβ_gt : 1 / p < β := by
      dsimp only [β]; linarith [one_div_lt_one_div_of_lt hq0 hqp]
    have hβ_lt : β < 1 / q := by dsimp only [β]; linarith [one_div_lt_one_div_of_lt hq0 hqp]
    have hβ_pos : 0 < β := lt_trans (one_div_pos.mpr hp0) hβ_gt
    have hexp2_d : ∀ a : ℕ, ∃ c : ℕ → ℝ, deriv^[a] (fun x : ℝ => rexp (β * x ^ 2)) =
          fun x => (∑ i ∈ range (a + 1), c i * x ^ i) * rexp (β * x ^ 2) := by
      intro a; induction a with
      | zero => exact ⟨fun _ => 1, by ext x; simp⟩
      | succ a ih =>
        rcases ih with ⟨c, hc⟩
        refine ⟨fun i => (if i < a then ((i + 1 : ℕ) : ℝ) * c (i + 1) else 0) + (if 1 ≤ i then 2 * β
          * c (i - 1) else 0), ?_⟩
        rw [iterate_succ_apply', hc]; ext x
        have hd1 : HasDerivAt (fun s => ∑ i ∈ range (a + 1), c i * s ^ i) (∑ i ∈ range (a + 1), c i
          * ((i : ℝ) * x ^ (i - 1))) x :=
          HasDerivAt.fun_sum fun i _ => by
            simpa [mul_assoc] using (hasDerivAt_pow i x).const_mul (c i)
        have hd2 : HasDerivAt (fun s : ℝ => rexp (β * s ^ 2)) (rexp (β * x ^ 2) * (2 * β * x)) x :=
          (((hasDerivAt_pow 2 x).const_mul β).congr_deriv (by ring)).exp
        refine (hd1.mul hd2).deriv.trans ?_
        have hs1 : ∑ i ∈ range (a + 2), (if i < a then ((i + 1 : ℕ) : ℝ) * c (i + 1) else 0) * x ^ i
          = ∑ i ∈ range (a + 1), c i * ((i : ℝ) * x ^ (i - 1)) := by
          rw [sum_range_succ, if_neg (by omega), zero_mul, add_zero,
            sum_range_succ, if_neg (by omega), zero_mul, add_zero]
          conv_rhs => rw [sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
          refine sum_congr rfl fun i hi => ?_
          rw [if_pos (Finset.mem_range.mp hi), Nat.add_sub_cancel]; push_cast; ring
        have hs2 : ∑ i ∈ range (a + 2), (if 1 ≤ i then 2 * β * c (i - 1) else 0) * x ^ i =
            (∑ i ∈ range (a + 1), c i * x ^ i) * (2 * β * x) := by
          rw [sum_range_succ', if_neg (by omega), zero_mul, add_zero, sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [if_pos (by omega : 1 ≤ i + 1), Nat.add_sub_cancel, pow_succ]; ring
        simp_rw [add_mul, sum_add_distrib, hs1, hs2]; ring
    let f : ℝ × ℝ → ℝ := fun z => rexp (β * z.1 ^ 2)
    have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := (contDiff_const.mul (contDiff_fst.pow 2)).exp
    have h1qβ : 0 < 1 - q * β := by
      have := mul_lt_mul_of_pos_left hβ_lt hq0; rw [mul_one_div_cancel hq0.ne'] at this; linarith
    have hfe : InSmoothSobolevCore ω (k - 1) (ofReal q) f := by
      refine ⟨hf_cd.of_le (WithTop.coe_le_coe.mpr le_top), fun α => (memLp_productWeight_iff hσm hσp
        hq (contDiff_mixedPartial_infty _ _ hf_cd).continuous.aestronglyMeasurable).mpr ?_⟩
      let deg : ℕ := α.1.1; obtain ⟨cP, hP⟩ := hexp2_d deg
      have hmp : mixedPartial (α.1.1, α.1.2) f = fun z => if (α.1.2 : ℕ) = 0 then (∑ i ∈ range (deg
        + 1), cP i * z.1 ^ i) * rexp (β * z.1 ^ 2) else
            0 := by
        ext z
        rw [show f = fun r : ℝ × ℝ => rexp (β * r.1 ^ 2) * (1 : ℝ) by ext; simp [f],
          congrFun (mixedPartial_tensor α.1.1 α.1.2 (fun s => rexp (β * s ^ 2)) (fun _ => (1 : ℝ)))
            z, hP]
        rcases h : (α.1.2 : ℕ) with _ | b
        · simp
        · rw [if_neg (Nat.succ_ne_zero b), iterate_succ_apply, show deriv (fun _ : ℝ => (1 :
            ℝ)) = 0 from funext fun _ => deriv_const _ 1]
          have hz : ∀ c, deriv^[c] (0 : ℝ → ℝ) = 0 := by
            intro c; induction c with
            | zero => rfl
            | succ c ih => rw [iterate_succ_apply', ih]; ext t; exact deriv_const t 0
          rw [hz]; simp
      simp_rw [hmp]; split_ifs
      · let γ : ℝ := (1 - q * β) / 2; have hγ : 0 < γ := half_pos h1qβ
        let CP : ℝ := ∑ i ∈ range (deg + 1), |cP i| * (i.factorial : ℝ)
        have hCP0 : 0 ≤ CP := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
        refine (((integrable_exp_neg_mul_sq hγ).const_mul (CP ^ q * rexp (q ^ 2 / (4 *
          γ)))).mul_prod hσi).mono' ((((((continuous_finsetSum _ fun i _ => continuous_const.mul
          (continuous_pow i)).mul (continuous_exp.comp (continuous_const.mul (continuous_pow
          2)))).abs.rpow_const fun _ => Or.inr hq0.le).comp continuous_fst).measurable.mul
          hωm).aestronglyMeasurable)
          (ae_of_all _ fun z => by
            dsimp only [ω, productWeight]
            rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
              (mul_nonneg (exp_pos _).le (hσp z.2).le)), abs_mul, mul_rpow (abs_nonneg _)
              (abs_nonneg _), abs_of_pos (exp_pos _), ← exp_mul, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (hσp z.2).le
            have hP1 : |∑ i ∈ range (deg + 1), cP i * z.1 ^ i| ≤ CP * rexp |z.1| := by
              rw [sum_mul]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
              rw [abs_mul, abs_pow, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [mul_comm (i.factorial : ℝ)]; exact (div_le_iff₀ (Nat.cast_pos.mpr
                (Nat.factorial_pos i))).mp ((single_le_sum (f := fun j : ℕ => |z.1| ^ j /
                (j.factorial : ℝ)) (fun _ _ => by positivity)
                (Finset.mem_range.mpr i.lt_succ_self)).trans (sum_le_exp_of_nonneg (abs_nonneg z.1)
                  (i + 1)))
            refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg
              _) hP1 hq0.le) (exp_pos _).le) (exp_pos _).le).trans ?_
            rw [mul_rpow hCP0 (exp_pos _).le, ← exp_mul, mul_assoc (CP ^ q), mul_assoc (CP ^ q),
              ← exp_add, ← exp_add, mul_assoc (CP ^ q), ← exp_add]
            refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
            have := sq_nonneg (2 * γ * |z.1| - q); rw [← sq_abs z.1]
            have hq2 : 4 * γ * (|z.1| * q + β * |z.1| ^ 2 * q + -|z.1| ^ 2) ≤
              4 * γ * (q ^ 2 / (4 * γ) + -γ * |z.1| ^ 2) := by
              rw [mul_add, mul_add, mul_add, mul_div_cancel₀ _ (by positivity)]; dsimp [γ]
                at this ⊢; nlinarith
            exact le_of_mul_le_mul_left hq2 (by positivity))
      · simp [zero_rpow hq0.ne']
    obtain ⟨u, hTu⟩ := hsj ⟨jetOfSmooth f hfe, jetOfSmooth_mem f hfe⟩
    let ixX : MultiIndex k := ⟨(⟨1, Nat.lt_succ_of_le hk⟩, 0), by simp [hk]⟩
    let ix0' : MultiIndex (k - 1) := ⟨(0, 0), Nat.zero_le _⟩
    have hua : ∀ n : ℕ, ∃ (v : ℝ × ℝ → ℝ) (hv : InSmoothSobolevCore ω k (ofReal p) v),
        dist (jetOfSmooth v hv) u.1 < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨_, ⟨v, hv, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp ((mem_weightedSobolevSpace_iff
        u.1).mp u.2) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨v, hv, by rwa [dist_comm]⟩
    choose vn hvn hvn_d using hua
    let un : ℕ → weightedSobolevSpace ω k (ofReal p) := fun n => ⟨jetOfSmooth (vn n) (hvn n),
      jetOfSmooth_mem (vn n) (hvn n)⟩
    have hun : Tendsto un atTop (nhds u) := Metric.tendsto_nhds.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); filter_upwards [eventually_ge_atTop N] with n hn
      exact (hvn_d n).trans ((one_div_lt (by positivity) hε).mpr
        (lt_of_lt_of_le hN (by linarith [Nat.cast_le (α := ℝ).mpr hn])))
    let _ : IsFiniteMeasure (weightMeasure ω) := isFP0 hωi
    have hae_eq : ((u : SobolevJet ω k (ofReal p)).ofLp ixX : ℝ × ℝ → ℝ) =ᵐ[volume] f := by
      have h1 : ((u : SobolevJet ω k (ofReal p)).ofLp ixX : ℝ × ℝ → ℝ) =ᵐ[weightMeasure ω] ((T u :
        SobolevJet ω (k - 1) (ofReal q)).ofLp ix0' : ℝ × ℝ → ℝ) := aeEqOfLpTen hp hq
        (((PiLp.continuous_apply _ _ ixX).continuousAt.tendsto).comp
        (continuous_subtype_val.continuousAt.tendsto.comp hun)) (((PiLp.continuous_apply _ _
        ix0').continuousAt.tendsto).comp (continuous_subtype_val.continuousAt.tendsto.comp
        (T.continuous.continuousAt.tendsto.comp hun)))
          fun n => by
            obtain ⟨htv, hTe⟩ := hT (vn n) (hvn n) (un n) rfl
            exact (MemLp.coeFn_toLp ((hvn n).2 ixX)).trans ((Lp.ext_iff.mp (congrArg (fun x =>
              x.ofLp ix0') hTe)).trans (MemLp.coeFn_toLp (htv.2 ix0'))).symm
      have h2 : ((u : SobolevJet ω k (ofReal p)).ofLp ixX : ℝ × ℝ → ℝ) =ᵐ[weightMeasure ω] f :=
        h1.trans (by
          have hTu' : (T u).1.ofLp ix0' = (hfe.2 ix0').toLp _ := congrArg (fun x => x.1.ofLp ix0')
            hTu
          rw [hTu']; exact (MemLp.coeFn_toLp (hfe.2 ix0')).trans (EventuallyEq.of_eq
            (by simp [ix0', mixedPartial])))
      unfold weightMeasure at h2; rw [EventuallyEq, ae_withDensity_iff hωm.ennreal_ofReal] at h2
      exact h2.mono fun z hz => hz (ofReal_pos.mpr (hωp z)).ne'
    have hf_mem_p : MemLp f (ofReal p) (weightMeasure ω) := (Lp.memLp ((u : SobolevJet ω k (ofReal
      p)).ofLp ixX)).ae_eq
        (by unfold weightMeasure; rw [EventuallyEq, ae_withDensity_iff hωm.ennreal_ofReal]
            exact hae_eq.mono fun z hz _ => hz)
    have hfi := (memLp_productWeight_iff hσm hσp hp hf_cd.continuous.aestronglyMeasurable).mp
      hf_mem_p
    have hpβ : 0 < p * β - 1 := by
      have := mul_lt_mul_of_pos_left hβ_gt hp0; rw [mul_one_div_cancel hp0.ne'] at this; linarith
    obtain ⟨y₀, hy₀⟩ := (show Integrable _ (volume.prod volume) from hfi).prod_left_ae.exists
    have hge1 : ∀ x : ℝ, σ y₀ ≤ |f (x, y₀)| ^ p * ω (x, y₀) := fun x => by
      dsimp only [f, ω, productWeight]
      rw [abs_of_pos (exp_pos _), rpow_def_of_pos (exp_pos _), log_exp, ← mul_assoc, ← exp_add,
        show β * x ^ 2 * p + -x ^ 2 = (p * β - 1) * x ^ 2 by ring]
      exact le_mul_of_one_le_left (hσp y₀).le (one_le_exp (mul_nonneg hpβ.le (sq_nonneg x)))
    have hle_top : ofReal (σ y₀) * (volume : Measure ℝ) univ ≤
        ∫⁻ x : ℝ, ‖|f (x, y₀)| ^ p * ω (x, y₀)‖ₑ := by
      rw [← lintegral_const]; exact lintegral_mono fun x => by
        rw [enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (by positivity) (hωp _).le)]
        exact ofReal_le_ofReal (hge1 x)
    have hce : ofReal (σ y₀) ≠ 0 := (ofReal_pos.mpr (hσp y₀)).ne'
    simp only [Real.volume_univ, ENNReal.mul_top hce] at hle_top; exact not_lt_of_ge hle_top hy₀.2
/-- Exact `q = p` uniqueness corollary. -/
theorem admissibleWeightedSobolev_spikeProductWeight_iff_eq {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (hp : 1 ≤
    p) (hq : 1 ≤ q) [Fact (1 ≤ ofReal p)] [Fact (1 ≤ ofReal q)] : AdmissibleWeightedSobolev
    (spikeProductWeight ((k : ℝ) * p)) k (ofReal p) (ofReal q) ↔ q = p := by
  refine ⟨fun hadm => ?_, fun heq => by
    subst heq; exact (admissibleWeightedSobolev_spikeProductWeight hk hp).1⟩
  obtain ⟨hgt, hlt⟩ := productWeight_exponent_trichotomy (measurable_spikeFactor ((k : ℝ) * p))
    (spikeFactor_pos _) (integrable_spikeFactor _) hk hp hq
  rcases lt_trichotomy q p with h1 | h2 | h3
  · rcases hadm with ⟨_, _, _, _, T, hTe, hTs⟩; exact absurd hTs ((hlt h1).2 T hTe)
  · exact h2
  · rcases hadm with ⟨_, _, _, _, T, hTe, _⟩; exact absurd ⟨T, hTe⟩ (hgt h3)
/-- Anisotropic multi-index rectangle `{0, ..., a} × {0, ..., b}`. -/
abbrev AnisotropicIndex (a b : ℕ) : Type := Fin (a + 1) × Fin (b + 1)
/-- Smooth core `C^{(a, b), p}(ℝ², ω)` of `C^{a+b}` functions whose mixed partials of order. -/
def InAnisotropicCore (ω : ℝ × ℝ → ℝ) (a b : ℕ) (p : ℝ≥0∞) (v : ℝ × ℝ → ℝ) : Prop := ContDiff ℝ ((a
    + b : ℕ)) v ∧ ∀ α : AnisotropicIndex a b, MemLp (mixedPartial (α.1, α.2) v) p (weightMeasure ω)
/-- Ambient `ℓ^p` anisotropic jet space `⨁_{i ≤ a, j ≤ b} L^p(ℝ², ω)`. -/
abbrev AnisotropicJet (ω : ℝ × ℝ → ℝ) (a b : ℕ) (p : ℝ≥0∞) : Type := WithLp p (AnisotropicIndex a b
    → Lp ℝ p (weightMeasure ω))
/-- Isometric anisotropic jet embedding of `v ∈ C^{(a, b), p}(ℝ², ω)`. -/
noncomputable def anisotropicJetOfSmooth {ω : ℝ × ℝ → ℝ} {a b : ℕ} {p : ℝ≥0∞} (v : ℝ × ℝ → ℝ) (hv :
    InAnisotropicCore ω a b p v) : AnisotropicJet ω a b p :=
  WithLp.toLp p fun α => (hv.2 α).toLp (mixedPartial (α.1, α.2) v)
/-- Image of the anisotropic smooth core inside `AnisotropicJet ω a b p`. -/
def anisotropicSmoothRange (ω : ℝ × ℝ → ℝ) (a b : ℕ) (p : ℝ≥0∞) : Set (AnisotropicJet ω a b p) :=
    {u | ∃ (v : ℝ × ℝ → ℝ) (hv : InAnisotropicCore ω a b p v), u = anisotropicJetOfSmooth v hv}
/-- Anisotropic weighted Sobolev space `W^{(a, b), p}(ℝ², ω)`. -/
noncomputable def anisotropicSobolevSpace (ω : ℝ × ℝ → ℝ) (a b : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (AnisotropicJet ω a b p) :=
  (Submodule.span ℝ (anisotropicSmoothRange ω a b p)).topologicalClosure
private lemma memAnI {ω : ℝ × ℝ → ℝ} {a b : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : AnisotropicJet ω a b
    p) :
    u ∈ anisotropicSobolevSpace ω a b p ↔ u ∈ closure (anisotropicSmoothRange ω a b p) := by
  have hadd : ∀ {x y}, x ∈ anisotropicSmoothRange ω a b p →
      y ∈ anisotropicSmoothRange ω a b p → x + y ∈ anisotropicSmoothRange ω a b p := by
    rintro _ _ ⟨v₁, h₁, rfl⟩ ⟨v₂, h₂, rfl⟩
    have heq : ∀ α : AnisotropicIndex a b, mixedPartial (α.1, α.2) (v₁ + v₂) = mixedPartial (α.1,
      α.2) v₁ + mixedPartial (α.1, α.2) v₂ := fun α => mixedPartial_add h₁.1 h₂.1
      (by have := α.1.2; have := α.2.2; omega)
    have h12 : InAnisotropicCore ω a b p (v₁ + v₂) := ⟨h₁.1.add h₂.1, fun α => (heq α) ▸ (h₁.2
      α).add (h₂.2 α)⟩
    refine ⟨v₁ + v₂, h12, PiLp.ext fun α => ?_⟩
    exact (show (h12.2 α).toLp _ = (h₁.2 α).toLp _ + (h₂.2 α).toLp _ from Lp.ext_iff.mpr
      ((MemLp.coeFn_toLp (h12.2 α)).trans ((EventuallyEq.of_eq (heq α)).trans (((Lp.coeFn_add _
      _).trans ((MemLp.coeFn_toLp (h₁.2 α)).add (MemLp.coeFn_toLp (h₂.2 α)))).symm)))).symm
  have hzero : (0 : AnisotropicJet ω a b p) ∈ anisotropicSmoothRange ω a b p := by
    have hz : InAnisotropicCore ω a b p 0 := ⟨contDiff_const, fun α => (mixedPartial_zero_fun α.1
      α.2).symm ▸ MemLp.zero⟩
    refine ⟨0, hz, PiLp.ext fun α => ?_⟩
    exact (show (hz.2 α).toLp _ = 0 from Lp.ext_iff.mpr ((MemLp.coeFn_toLp (hz.2 α)).trans
      ((EventuallyEq.of_eq (mixedPartial_zero_fun α.1 α.2)).trans (Lp.coeFn_zero ℝ p (weightMeasure
      ω)).symm))).symm
  have hsmul : ∀ (c : ℝ) {x}, x ∈ anisotropicSmoothRange ω a b p →
      c • x ∈ anisotropicSmoothRange ω a b p := by
    rintro c _ ⟨v, hv, rfl⟩
    have hcv : InAnisotropicCore ω a b p (c • v) := ⟨contDiff_const.smul hv.1, fun α =>
      (mixedPartial_const_smul α.1 α.2 c v) ▸ (hv.2 α).const_smul c⟩
    refine ⟨c • v, hcv, PiLp.ext fun α => ?_⟩
    exact (show (hcv.2 α).toLp _ = c • (hv.2 α).toLp _ from Lp.ext_iff.mpr ((MemLp.coeFn_toLp (hcv.2
      α)).trans ((EventuallyEq.of_eq (mixedPartial_const_smul α.1 α.2 c v)).trans (((Lp.coeFn_smul c
      _).trans ((MemLp.coeFn_toLp (hv.2 α)).const_smul c)).symm)))).symm
  have hsub : Submodule.span ℝ (anisotropicSmoothRange ω a b p) =
      { carrier := anisotropicSmoothRange ω a b p, add_mem' := hadd,
        zero_mem' := hzero, smul_mem' := hsmul } :=
    le_antisymm (Submodule.span_le.mpr fun _ h => h) Submodule.subset_span
  change u ∈ closure (Submodule.span ℝ (anisotropicSmoothRange ω a b p) : Set _) ↔ _; rw [hsub]; rfl
lemma anisotropicAmbientPartialX_bound (ω : ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u :
    AnisotropicJet ω 1 m p) : ‖(WithLp.toLp p fun α : AnisotropicIndex 0 m => u.ofLp (1, α.2) :
    AnisotropicJet ω 0 m p)‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]; let sh : AnisotropicIndex 0 m → AnisotropicIndex 1 m := fun α => (1, α.2)
  have hnj : Injective sh := fun α β h => Prod.ext (Fin.ext
    (by have := α.1.2; have := β.1.2; omega))
      (congrArg (Prod.snd : AnisotropicIndex 1 m → Fin (m + 1)) h)
  rcases eq_or_ne p ⊤ with rfl | hpt
  · have : Nonempty (AnisotropicIndex 0 m) := ⟨(0, 0)⟩; rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact ciSup_le fun α => le_ciSup (f := fun i => ‖u.ofLp i‖) (Finite.bddAbove_range _) (sh α)
  · have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one (ENNReal.toReal_one ▸ (toReal_le_toReal
      ENNReal.one_ne_top hpt).mpr Fact.out)
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    refine rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (norm_nonneg _) _) ?_ (one_div_nonneg.mpr
      hp0.le)
    have hsm := Finset.sum_le_univ_sum_of_nonneg (f := fun β : AnisotropicIndex 1 m => ‖u.ofLp β‖ ^
      p.toReal) (s := Finset.univ.map ⟨sh, hnj⟩) (fun _ => rpow_nonneg (norm_nonneg _) _)
    rw [Finset.sum_map] at hsm; exact hsm
noncomputable def anisotropicAmbientPartialX (ω : ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AnisotropicJet ω 1 m p →L[ℝ] AnisotropicJet ω 0 m p :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp p fun α => u.ofLp (1, α.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (anisotropicAmbientPartialX_bound ω m p)
lemma inAnisotropicCore_partialX {ω : ℝ × ℝ → ℝ} {m : ℕ} {p : ℝ≥0∞} {v : ℝ × ℝ → ℝ} (hv :
    InAnisotropicCore ω 1 m p v) : InAnisotropicCore ω 0 m p (partialX v) :=
  ⟨by simpa only [zero_add] using contDiff_partialX (show ContDiff ℝ ((m + 1 : ℕ)) v by
      simpa only [Nat.add_comm 1 m] using hv.1),
    fun α => by
      have heq : (α.1 : ℕ) = 0 := Fin.val_eq_zero α.1
      rw [heq, mixedPartial_partialX]; exact hv.2 (1, α.2)⟩
lemma anisotropicAmbientPartialX_maps (ω : ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {u :
    AnisotropicJet ω 1 m p} (hu : u ∈ anisotropicSobolevSpace ω 1 m p) :
    anisotropicAmbientPartialX ω m p u ∈ anisotropicSobolevSpace ω 0 m p := by
  rw [memAnI] at hu ⊢
  refine closure_mono ?_ (image_closure_subset_closure_image (anisotropicAmbientPartialX ω m
    p).continuous (mem_image_of_mem _ hu))
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; refine ⟨partialX v, inAnisotropicCore_partialX hv, ?_⟩
  apply PiLp.ext; intro α
  change (hv.2 (1, α.2)).toLp _ = ((inAnisotropicCore_partialX hv).2 α).toLp _
  exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (by
    rw [Fin.val_eq_zero α.1, mixedPartial_partialX]; rfl))
/-- Canonical bounded linear operator `∂_x : W^{(1, m), p}(ℝ², ω) →L[ℝ] W^{(0, m), p}(ℝ², ω)`. -/
noncomputable def anisotropicPartialX (ω : ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    anisotropicSobolevSpace ω 1 m p →L[ℝ] anisotropicSobolevSpace ω 0 m p :=
  ((anisotropicAmbientPartialX ω m p).comp (anisotropicSobolevSpace ω 1 m p).subtypeL).codRestrict
    (anisotropicSobolevSpace ω 0 m p) (fun u => anisotropicAmbientPartialX_maps ω m p u.2)
private lemma gaus0 : gaussianWeight = productWeight (fun y => rexp (-y ^ 2)) :=
  funext fun z => by dsimp only [gaussianWeight, productWeight]; rw [neg_add, exp_add]
/-- Distributional regularity of `W^{(a, b), p}(ℝ², γ_2)`. -/
theorem anisotropicGaussian_weakDerivatives (a b : ℕ) {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] (u
    : anisotropicSobolevSpace gaussianWeight a b (ofReal p)) (α : AnisotropicIndex a b) :
    IsWeakMixedPartial (α.1, α.2) ((u : AnisotropicJet gaussianWeight a b (ofReal p)).ofLp (0, 0))
      ((u : AnisotropicJet gaussianWeight a b (ofReal p)).ofLp α) := by
  have hγ_c : Continuous gaussianWeight := continuous_exp.comp (((continuous_fst.pow 2).add
    (continuous_snd.pow 2)).neg)
  have hbp : ∀ {x₁ x₂ y₁ y₂ : ℝ}, x₁ < x₂ → y₁ < y₂ → ∃ K ≥ (0 : ℝ), ∀ F : Lp ℝ (ofReal p)
    (weightMeasure gaussianWeight), IntegrableOn (F : ℝ × ℝ → ℝ) (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂) ∧
          ∫ z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, |(F : ℝ × ℝ → ℝ) z| ≤ K * ‖F‖ := fun hx hy => by
    obtain ⟨m, _, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨(_, _), ⟨le_rfl,
      hx.le⟩, ⟨le_rfl, hy.le⟩⟩ hγ_c.continuousOn
    exact l1_bound_of_localBp_rect hγ_c.measurable (ae_of_all _ gaussianWeight_pos) hp (fun _ =>
      ⟨gaussianWeight m, gaussianWeight_pos m, (ae_restrict_mem (measurableSet_Ioo.prod
      measurableSet_Ioo)).mono fun z hz => hmin ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self
      hz.2⟩⟩) (fun hp1 => lt_of_le_of_lt (setLIntegral_mono measurable_const fun z hz =>
      ofReal_le_ofReal (rpow_le_rpow_of_nonpos (gaussianWeight_pos m) (hmin ⟨Ioo_subset_Icc_self
      hz.1, Ioo_subset_Icc_self hz.2⟩) (div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (sub_pos.mpr hp1).le)))
        (by rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod];             exact
              mul_lt_top ofReal_lt_top (mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)))
  have hli : ∀ F : Lp ℝ (ofReal p) (weightMeasure gaussianWeight), LocallyIntegrable (F : ℝ × ℝ → ℝ)
    := fun F z => ⟨Ioo (z.1 - 1) (z.1 + 1) ×ˢ Ioo (z.2 - 1) (z.2 + 1), (isOpen_Ioo.prod
    isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ((Exists.choose_spec (hbp (x₁ := z.1 - 1) (x₂ := z.1 + 1) (y₁ := z.2 - 1) (y₂ := z.2 + 1)
        (by linarith) (by linarith))).2 F).1⟩
  refine ⟨hli (u.1.ofLp (0, 0)), hli (u.1.ofLp α), fun x₁ x₂ y₁ y₂ ψ₁ ψ₂ hx hy hψ₁ hψ₂ ho₁ ho₂ =>
    ?_⟩
  obtain ⟨K, hK0, hKF⟩ := hbp hx hy
  have hic : ∀ (β : AnisotropicIndex a b) {Φ : ℝ × ℝ → ℝ}, Continuous Φ → Continuous fun W :
    AnisotropicJet gaussianWeight a b (ofReal p) => ∫ z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, (W.ofLp β : ℝ × ℝ
    → ℝ) z * Φ z := fun β {_} hΦ => (rectIntCon hγ_c.measurable (ae_of_all _ gaussianWeight_pos) hK0
    hKF hΦ).comp (PiLp.continuous_apply _ _ β)
  refine closure_minimal ?_ (isClosed_eq (hic α ((hψ₁.continuous.comp continuous_fst).mul
    (hψ₂.continuous.comp continuous_snd))) (continuous_const.mul (hic (0, 0)
    (((contDiff_iterate_deriv hψ₁ _).continuous.comp continuous_fst).mul ((contDiff_iterate_deriv
    hψ₂ _).continuous.comp continuous_snd))))) ((memAnI u.1).mp u.2)
  rintro _ ⟨v, hv, rfl⟩; have hca : ∀ β : AnisotropicIndex a b, ((anisotropicJetOfSmooth v hv).ofLp
    β : ℝ × ℝ → ℝ) =ᵐ[volume] mixedPartial (β.1, β.2) v := fun
        β => by
    have h := MemLp.coeFn_toLp (hv.2 β); unfold weightMeasure at h
    rw [EventuallyEq, ae_withDensity_iff hγ_c.measurable.ennreal_ofReal] at h
    exact h.mono fun z hz => hz (ofReal_pos.mpr (gaussianWeight_pos z)).ne'
  have hQm : MeasurableSet (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂) := measurableSet_Ioo.prod measurableSet_Ioo
  exact (setIntegral_congr_ae hQm ((hca α).mono fun _ hz _ => congrArg (· * _) hz)).trans
    ((rect_ibp_2d hx hy α.1 α.2 (hv.1.of_le (Nat.cast_le.mpr (by omega))) hψ₁ hψ₂ ho₁ ho₂).trans
      (congrArg _ (setIntegral_congr_ae hQm ((hca (0, 0)).mono fun _ hz _ => congrArg (· * _)
        hz)).symm))
/-- Smooth-Gaussian anisotropic resolution (all tangential orders `m : ℕ`, all `1 ≤ p < ∞`). -/
theorem anisotropicGaussian_surjective_and_split (m : ℕ) {p C : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal
    p)] (hC : C ∈ hardyAdmissibleConstants 2 p) : InAnisotropicCore gaussianWeight 1 m (ofReal p)
    (fun z => z.1) ∧ InAnisotropicCore gaussianWeight 1 m (ofReal p) (fun z => rexp z.1) ∧
    InAnisotropicCore gaussianWeight 1 m (ofReal p) (fun z => z.2) ∧ InAnisotropicCore
    gaussianWeight 1 m (ofReal p) (fun z => rexp z.2) ∧ (∀ (v : ℝ × ℝ → ℝ) (hv : InAnisotropicCore
    gaussianWeight 1 m (ofReal p) v) (u : anisotropicSobolevSpace gaussianWeight 1 m (ofReal p)), (u
    : AnisotropicJet gaussianWeight 1 m (ofReal p)) = anisotropicJetOfSmooth v hv →
    (anisotropicPartialX gaussianWeight m (ofReal p) u : AnisotropicJet gaussianWeight 0 m (ofReal
    p)) = anisotropicJetOfSmooth (partialX v) (inAnisotropicCore_partialX hv)) ∧ Surjective
    (anisotropicPartialX gaussianWeight m (ofReal p)) ∧ ‖anisotropicPartialX gaussianWeight m
    (ofReal p)‖ = 1 ∧ ∃ S : anisotropicSobolevSpace gaussianWeight 0 m (ofReal p) →L[ℝ]
    anisotropicSobolevSpace gaussianWeight 1 m (ofReal p), (anisotropicPartialX gaussianWeight m
    (ofReal p)).comp S = .id ℝ _ ∧ ‖S‖ ≤ (1 + C ^ p) ^ (1 / p) ∧ (S.comp (anisotropicPartialX
    gaussianWeight m (ofReal p))).comp (S.comp (anisotropicPartialX gaussianWeight m (ofReal p))) =
    S.comp (anisotropicPartialX gaussianWeight m (ofReal p)) ∧ LinearMap.ker (S.comp
    (anisotropicPartialX gaussianWeight m (ofReal p))).toLinearMap
          = LinearMap.ker (anisotropicPartialX gaussianWeight m (ofReal p)).toLinearMap := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htr : (ofReal p).toReal = p := toReal_ofReal hp0.le; let σ : ℝ → ℝ := fun y => rexp (-y ^ 2)
  have hσ_m : Measurable σ := continuous_exp.measurable.comp (measurable_id.pow_const 2).neg
  have hσp : ∀ y, 0 < σ y := fun _ => exp_pos _
  have hgw : ∀ t : ℝ, expPowerWeight 2 t = σ t := fun t => by rw [expPowerWeight, rpow_two, sq_abs]
  have hσi : Integrable σ := (integrable_expPowerWeight two_pos).congr (ae_of_all _ hgw)
  have hγ_m : Measurable gaussianWeight := gaus0 ▸ (hσ_m.comp measurable_fst).mul (hσ_m.comp
    measurable_snd)
  have hγ_nn : ∀ z, 0 ≤ gaussianWeight z := fun z => (gaussianWeight_pos z).le
  have hγ_int : Integrable gaussianWeight := gaus0 ▸ hσi.mul_prod hσi
  obtain ⟨hgy, hgey⟩ := (integrable_exp_expPowerWeight_iff two_pos hp).mpr one_lt_two
  simp_rw [hgw] at hgy hgey
  obtain ⟨hg1, hg2, hg3, hg4⟩ := generators_inSmoothSobolevCore_productWeight hσ_m hσp hσi (1 + m)
    hp hgy hgey
  rw [← gaus0] at hg1 hg2 hg3 hg4
  have htan : ∀ {v}, InSmoothSobolevCore gaussianWeight (1 + m) (ofReal p) v → InAnisotropicCore
    gaussianWeight 1 m (ofReal p) v := fun hv => ⟨hv.1, fun α => hv.2 ⟨(⟨α.1,
    by have := α.1.2; omega⟩, ⟨α.2, by have := α.2.2; omega⟩),
      by simp; have := α.1.2; have := α.2.2; omega⟩⟩
  have hext : ∀ (v : ℝ × ℝ → ℝ) (hv : InAnisotropicCore gaussianWeight 1 m (ofReal p) v) (u :
    anisotropicSobolevSpace gaussianWeight 1 m (ofReal p)), (u : AnisotropicJet _ _ _ _) =
    anisotropicJetOfSmooth v hv → (anisotropicPartialX gaussianWeight m (ofReal p) u :
    AnisotropicJet _ _ _ _) =
        anisotropicJetOfSmooth (partialX v) (inAnisotropicCore_partialX hv) := fun v hv u hu => by
    change anisotropicAmbientPartialX gaussianWeight m (ofReal p) u.1 = _
    rw [hu]; apply PiLp.ext; intro α; rw [Lp.ext_iff]
    exact (MemLp.coeFn_toLp (hv.2 (1, α.2))).trans ((EventuallyEq.of_eq (by
      rw [Fin.val_eq_zero α.1, mixedPartial_partialX]; rfl)).trans
      (MemLp.coeFn_toLp ((inAnisotropicCore_partialX hv).2 α)).symm)
  let H₀ : Lp ℝ (ofReal p) (weightMeasure gaussianWeight) →L[ℝ] Lp ℝ (ofReal p) (weightMeasure
    gaussianWeight) := gaus0.symm ▸ planarHardyCLM hσ_m hσp hp hC
  have hH₀l : ‖H₀‖ ≤ C := (show ∀ (w : ℝ × ℝ → ℝ) (hw : productWeight σ = w), ‖(hw ▸ planarHardyCLM
    hσ_m hσp hp hC : Lp ℝ (ofReal p) (weightMeasure w) →L[ℝ]
            Lp ℝ (ofReal p) (weightMeasure w))‖ ≤ C from by
      rintro _ rfl; unfold planarHardyCLM; exact LinearMap.mkContinuous_norm_le _ hC.1 _)
      gaussianWeight gaus0.symm
  have hH₀n : ∀ F, ‖H₀ F‖ ≤ C * ‖F‖ := fun F => (H₀.le_opNorm F).trans (mul_le_mul_of_nonneg_right
    hH₀l (norm_nonneg F))
  let sFn : AnisotropicJet gaussianWeight 0 m (ofReal p) → AnisotropicJet gaussianWeight 1 m (ofReal
    p) := fun U => WithLp.toLp (ofReal p) fun α => if (α.1 : ℕ) = 0 then H₀ (U.ofLp (0, α.2)) else
    U.ofLp (0, α.2)
  let amS : AnisotropicJet gaussianWeight 0 m (ofReal p) →L[ℝ] AnisotropicJet gaussianWeight 1 m
    (ofReal p) := LinearMap.mkContinuous
      { toFun := sFn
        map_add' := fun U V => by
          apply PiLp.ext; intro α; change (sFn (U + V)).ofLp α = (sFn U).ofLp α + (sFn V).ofLp α
          dsimp only [sFn]; split_ifs; exacts [H₀.map_add _ _, rfl]
        map_smul' := fun c U => by
          apply PiLp.ext; intro α; change (sFn (c • U)).ofLp α = c • (sFn U).ofLp α
          dsimp only [sFn]; split_ifs; exacts [H₀.map_smul c _, rfl] }
      ((1 + C ^ p) ^ (1 / p))
      (fun U => by
        have htot : ‖sFn U‖ ^ p ≤ (1 + C ^ p) * ‖U‖ ^ p := by
          rw [PiLp.norm_eq_sum (by rw [htr]; exact hp0), PiLp.norm_eq_sum (by rw [htr]; exact hp0),
            htr, one_div, rpow_inv_rpow (sum_nonneg fun _ _ => by positivity) hp0.ne',
            rpow_inv_rpow (sum_nonneg fun _ _ => by positivity) hp0.ne',
            Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
          have h0 : ∑ j : Fin (m + 1), ‖(sFn U).ofLp (0, j)‖ ^ p ≤
              C ^ p * ∑ j : Fin (m + 1), ‖U.ofLp (0, j)‖ ^ p := by
            rw [mul_sum]; refine sum_le_sum fun j _ => ?_; change ‖H₀ (U.ofLp (0, j))‖ ^ p ≤ _
            rw [← mul_rpow hC.1 (norm_nonneg _)]; exact rpow_le_rpow (norm_nonneg _) (hH₀n _) hp0.le
          have h1 : ∑ j : Fin (m + 1), ‖(sFn U).ofLp (1, j)‖ ^ p = ∑ j : Fin (m + 1), ‖U.ofLp (0,
            j)‖ ^ p := sum_congr rfl fun _ _ => rfl
          rw [h1]; linarith
        have hpow := rpow_le_rpow (by positivity) htot (one_div_nonneg.mpr hp0.le)
        rwa [one_div, rpow_rpow_inv (norm_nonneg _) hp0.ne',
          mul_rpow (by have := hC.1; positivity) (by positivity),
          rpow_rpow_inv (norm_nonneg _) hp0.ne', ← one_div] at hpow)
  have hmps : ∀ (f : ℝ × ℝ → ℝ) (hf : InAnisotropicCore gaussianWeight 0 m (ofReal p) f), ContDiff ℝ
    (⊤ : ℕ∞) f → amS (anisotropicJetOfSmooth f hf) ∈ anisotropicSmoothRange gaussianWeight 1 m
        (ofReal p) := fun f hf hf_cd => by
    let D : ℕ × ℕ → ℝ × ℝ → ℝ := fun ab => if ab.1 = 0 then planarHardy (mixedPartial (0, ab.2) f)
      else mixedPartial (ab.1 - 1, ab.2) f
    obtain ⟨hGd, hGmp⟩ := plaP6 hf_cd
    have hGcr : InAnisotropicCore gaussianWeight 1 m (ofReal p) (D (0, 0)) := by
      refine ⟨hGd.of_le (WithTop.coe_le_coe.mpr le_top), fun α => ?_⟩
      rw [hGmp]; dsimp only [D]; split_ifs with ha
      · have hfj : MemLp (mixedPartial (0, α.2) f) (ofReal p) (weightMeasure (productWeight σ)) :=
          gaus0 ▸ hf.2 (0, α.2)
        have hfi := (memLp_productWeight_iff hσ_m hσp hp (contDiff_mixedPartial_infty 0 α.2
          hf_cd).continuous.aestronglyMeasurable).mp hfj
        have hpb := planarHardy_bound hσ_m hσp hp hC (contDiff_mixedPartial_infty 0 α.2
          hf_cd).continuous.aestronglyMeasurable hfi
        have hmp := (memLp_productWeight_iff hσ_m hσp hp hpb.1).mpr hpb.2.1; rwa [← gaus0] at hmp
      · have ha1 : (α.1 : ℕ) = 1 := by have := α.1.2; omega
        have h0 := hf.2 (0, α.2); simp only [Fin.val_zero] at h0
        simpa only [ha1, Nat.sub_self] using h0
    refine ⟨D (0, 0), hGcr, ?_⟩; apply PiLp.ext; intro α
    change (sFn (anisotropicJetOfSmooth f hf)).ofLp α = (hGcr.2 α).toLp _
    dsimp only [sFn]; split_ifs with ha
    · rw [Lp.ext_iff]
      have h1 : (((hf.2 (0, α.2)).toLp (mixedPartial (0, α.2) f) : Lp ℝ _ _) : ℝ × ℝ → ℝ)
          =ᵐ[volume] mixedPartial (0, α.2) f := by
        have h := MemLp.coeFn_toLp (hf.2 (0, α.2))
        unfold weightMeasure at h; rw [EventuallyEq, ae_withDensity_iff hγ_m.ennreal_ofReal] at h
        exact h.mono fun z hz => hz (ofReal_pos.mpr (gaussianWeight_pos z)).ne'
      have hph : planarHardy (((hf.2 (0, α.2)).toLp (mixedPartial (0, α.2) f) : Lp ℝ _ _) :
          ℝ × ℝ → ℝ) =ᵐ[weightMeasure gaussianWeight] mixedPartial (α.1, α.2) (D (0, 0)) := by
        have hp2 : ∀ᵐ z : ℝ × ℝ, ∀ᵐ x : ℝ, (((hf.2 (0, α.2)).toLp (mixedPartial (0, α.2) f) : Lp ℝ _
          _) : ℝ × ℝ → ℝ) (x, z.2) = mixedPartial (0, α.2) f (x, z.2) :=
          Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν
          := (volume : Measure ℝ))).quasiMeasurePreserving.ae h1))
        rw [hGmp]; dsimp only [D]; rw [if_pos ha]
        unfold weightMeasure; rw [EventuallyEq, ae_withDensity_iff hγ_m.ennreal_ofReal]
        exact hp2.mono fun z hz _ => intervalIntegral.integral_congr_ae (hz.mono fun t ht _ => ht)
      have hH_coe : (H₀ ((hf.2 (0, α.2)).toLp (mixedPartial (0, α.2) f)) : ℝ × ℝ → ℝ)
        =ᵐ[weightMeasure gaussianWeight] planarHardy (((hf.2 (0, α.2)).toLp (mixedPartial (0, α.2)
        f) : Lp ℝ _ _) : ℝ × ℝ → ℝ) :=
            by
        have hgen : ∀ (ω' : ℝ × ℝ → ℝ) (he : ω' = productWeight σ) (F : Lp ℝ (ofReal p)
          (weightMeasure ω')), ((he ▸ planarHardyCLM hσ_m hσp hp hC : Lp ℝ (ofReal p) (weightMeasure
          ω') →L[ℝ] Lp ℝ (ofReal p) (weightMeasure ω')) F : ℝ × ℝ → ℝ)
            =ᵐ[weightMeasure ω'] planarHardy F := by
          intro ω' he F; subst he; exact planCoe hσ_m hσp hp hC F
        exact hgen gaussianWeight gaus0 _
      exact (hH_coe.trans hph).trans (MemLp.coeFn_toLp _).symm
    · have ha1 : (α.1 : ℕ) = 1 := by have := α.1.2; omega
      rw [Lp.ext_iff]
      exact (MemLp.coeFn_toLp (hf.2 (0, α.2))).trans ((EventuallyEq.of_eq (by
        rw [hGmp]; dsimp only [D]; rw [if_neg ha, ha1, Nat.sub_self]; rfl)).trans
        (MemLp.coeFn_toLp (hGcr.2 α)).symm)
  have hdna : ∀ (g : ℝ × ℝ → ℝ) (hg : InAnisotropicCore gaussianWeight 0 m (ofReal p) g) {δ : ℝ}, 0
    < δ → ∃ (f : ℝ × ℝ → ℝ) (hf : InAnisotropicCore gaussianWeight 0 m (ofReal p) f), ContDiff ℝ (⊤
    : ℕ∞) f ∧ ‖anisotropicJetOfSmooth f hf - anisotropicJetOfSmooth g hg‖ < δ :=
          by
    intro g hg δ hδ; have hgcd : ContDiff ℝ m g := by simpa using hg.1
    obtain ⟨β, Mβ, hβc, hβb, _, hβo, _, hβs, hβi⟩ := exisScaCut
    let gN : ℕ → ℝ × ℝ → ℝ := fun n z => (β (z.1 / ((n : ℝ) + 1)) * β (z.2 / ((n : ℝ) + 1))) * g z
    have hmp : ∀ n (j : Fin (m + 1)) z, mixedPartial (0, j) (gN n) z = ∑ i ∈ range ((j : ℕ) + 1),
      ((j : ℕ).choose i : ℝ) * (β (z.1 / ((n : ℝ) + 1)) * deriv^[i] (fun s => β (s / ((n : ℝ) + 1)))
      z.2) * mixedPartial (0, (j : ℕ) - i) g z := fun n j z => (mixP2 ((hβc.comp
      (contDiff_fst.div_const _)).mul
        (hβc.comp (contDiff_snd.div_const _))) hgcd (a := 0) (b := j) (by omega) z).trans (by
        rw [Finset.range_one, sum_singleton]; refine sum_congr rfl fun i _ => ?_
        have ht := congrFun (mixedPartial_tensor 0 i (fun s => β (s / ((n : ℝ) + 1))) (fun s => β (s
          / ((n : ℝ) + 1)))) z
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        exact congrArg (fun u => ((j : ℕ).choose i : ℝ) * u * mixedPartial (0, (j : ℕ) - i) g z) ht)
    have hbdi : ∀ (n i : ℕ) (z : ℝ × ℝ), |β (z.1 / ((n : ℝ) + 1)) * deriv^[i] (fun s => β (s / ((n :
      ℝ) + 1))) z.2| ≤ Mβ i :=
      fun n i z => by
        rw [abs_mul, abs_of_nonneg (hβb _).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hβb _).2).trans (hβs
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) i z.2)
    have hgNc : ∀ n, InAnisotropicCore gaussianWeight 0 m (ofReal p) (gN n) := fun n => ⟨(((hβc.comp
      (contDiff_fst.div_const _)).mul (hβc.comp (contDiff_snd.div_const _))).of_le
      (WithTop.coe_le_coe.mpr le_top)).mul hg.1, fun
          α => by
        simp only [Fin.val_eq_zero α.1, funext (hmp n α.2)]
        exact memLp_finsetSum _ fun i hi => mlpMb (hg.2 (0, ⟨(α.2 : ℕ) - i, by omega⟩))
          (continuous_const.mul ((hβc.continuous.comp (continuous_fst.div_const ((n : ℝ) + 1))).mul
            ((contDiff_iterate_deriv (hβc.comp (contDiff_id.div_const ((n : ℝ) + 1)))
            i).continuous.comp continuous_snd))).aestronglyMeasurable
          fun z => by
            have hc0 : (0 : ℝ) ≤ ((α.2 : ℕ).choose i : ℝ) := Nat.cast_nonneg _
            exact (abs_mul (((α.2 : ℕ).choose i : ℝ)) _).trans_le ((abs_of_nonneg hc0).symm ▸
              mul_le_mul_of_nonneg_left (hbdi n i z) hc0)⟩
    have hsub : ∀ {u v} (hu : InAnisotropicCore gaussianWeight 0 m (ofReal p) u) (hv :
      InAnisotropicCore gaussianWeight 0 m (ofReal p) v), ‖anisotropicJetOfSmooth u hu -
      anisotropicJetOfSmooth v hv‖ ^ p = ∑ j : Fin (m + 1), ∫ z, |mixedPartial (0, j) u z -
      mixedPartial (0, j) v z| ^ p * gaussianWeight z :=
      fun {u v} hu hv => by
        rw [PiLp.norm_eq_sum (by rwa [htr]), htr, one_div,
          rpow_inv_rpow (sum_nonneg fun _ _ => by positivity) hp0.ne',
          Fintype.sum_prod_type, Fin.sum_univ_one]
        refine sum_congr rfl fun j _ => ?_
        rw [show (anisotropicJetOfSmooth u hu - anisotropicJetOfSmooth v hv).ofLp (0, j) = ((hu.2
          ((0 : Fin 1), j)).sub (hv.2 ((0 : Fin 1), j))).toLp _ from Lp.ext_iff.mpr ((Lp.coeFn_sub _
          _).trans (((MemLp.coeFn_toLp (hu.2 ((0 : Fin 1), j))).sub (MemLp.coeFn_toLp (hv.2 ((0 :
          Fin 1), j)))).trans (MemLp.coeFn_toLp _).symm)), nrmLp hγ_m hγ_nn hp0]; rfl
    have hgi : ∀ j : Fin (m + 1), Integrable (fun z => |mixedPartial (0, j) g z| ^ p *
      gaussianWeight z) := fun j => gaus0 ▸ (memLp_productWeight_iff hσ_m hσp hp (cont1 hgcd
      (by omega)).continuous.aestronglyMeasurable).mp
        (gaus0 ▸ hg.2 (0, j))
    have ht : Tendsto (fun n => ‖anisotropicJetOfSmooth (gN n) (hgNc n) - anisotropicJetOfSmooth g
      hg‖ ^ p) atTop (nhds 0) := by
      simp_rw [fun n => hsub (hgNc n) hg]; rw [show (0 : ℝ) = ∑ _ : Fin (m + 1), 0 by simp]
      refine tendsto_finsetSum _ fun j _ => (show (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) by simp) ▸
        tendsto_integral_of_dominated_convergence
        (F := fun n z => |mixedPartial (0, (j : ℕ)) (gN n) z - mixedPartial (0, (j : ℕ)) g z| ^ p *
          gaussianWeight z)
        (fun z => (2 : ℝ) ^ p * ((((j : ℕ) + 1 : ℕ) : ℝ) ^ p * ∑ i ∈ range ((j : ℕ) + 1), (((j :
          ℕ).choose i : ℝ) * Mβ i) ^ p * (|mixedPartial (0, (j : ℕ) - i) g z| ^ p * gaussianWeight
          z) + |mixedPartial (0, j) g z| ^ p * gaussianWeight z))
        (fun n => ((((cont1 (a := 0) (b := j) (by simpa using (hgNc n).1 : ContDiff ℝ m _)
          (by have := j.2; omega)).continuous.sub
          (cont1 (a := 0) (b := j) hgcd (by have := j.2; omega)).continuous).abs.rpow_const fun _ =>
            Or.inr hp0.le).measurable.mul
          hγ_m).aestronglyMeasurable)
        (Integrable.const_mul ((Integrable.const_mul (integrable_finsetSum _ fun i _ => (hgi ⟨(j :
          ℕ) - i, by omega⟩).const_mul _) _).add (hgi j)) _)
        (fun n => ae_of_all _ fun z => by
          dsimp; rw [abs_of_nonneg (mul_nonneg (by positivity) (hγ_nn z))]
          have h1 := absRp hp0 (mixedPartial (0, j) (gN n) z) (-mixedPartial (0, j) g z)
          rw [← sub_eq_add_neg, abs_neg] at h1
          have h2 : |mixedPartial (0, j) (gN n) z| ^ p ≤ (((j : ℕ) + 1 : ℕ) : ℝ) ^ p * ∑ i ∈ range
            ((j : ℕ) + 1), (((j : ℕ).choose i : ℝ) * Mβ i) ^ p *
                |mixedPartial (0, (j : ℕ) - i) g z| ^ p := by
            rw [hmp n j z]; refine (absSumRpoLe _ _ hp0).trans (by
              rw [card_range]; exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => by
                rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]
                refine mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) ?_ hp0.le)
                  (by positivity)
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul_of_nonneg_left (hbdi n i z) (Nat.cast_nonneg _)) (by positivity))
          refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2
            le_rfl) (by positivity))) (hγ_nn z)).trans_eq ?_
          simp only [mul_add, add_mul, sum_mul, mul_sum, mul_assoc])
        (ae_of_all _ fun z => by
          obtain ⟨N, hN⟩ := exists_nat_gt (max |z.1| |z.2|)
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
          have hR : max |z.1| |z.2| < (n : ℝ) + 1 := hN.trans_le
            (by linarith [(Nat.cast_le (α := ℝ)).mpr hn])
          have he : mixedPartial (0, j) (gN n) z = mixedPartial (0, j) g z := by
            rw [hmp n j z, sum_eq_single 0 (fun i _ hi => by
                rw [hβi (by positivity) i z.2 ((le_max_right _ _).trans_lt hR), if_neg hi]; ring)
              (fun h => (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim)]
            have b1 := hβi (by positivity : (0 : ℝ) < (n : ℝ) + 1) 0 z.1
              ((le_max_left _ _).trans_lt hR)
            have b2 := hβi (by positivity : (0 : ℝ) < (n : ℝ) + 1) 0 z.2
              ((le_max_right _ _).trans_lt hR)
            simp only [iterate_zero, id] at b1 b2; simp [b1, b2]
          dsimp; rw [he, sub_self, abs_zero, zero_rpow hp0.ne', zero_mul])
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (rpow_pos_of_pos (half_pos hδ) p))).exists
    let B₀ : ℝ := 2 * ((N : ℝ) + 1); let K : ℝ := ((m + 1 : ℕ) : ℝ) * (∫ z, gaussianWeight z) + 1
    have hKp : 0 < K := by have : 0 ≤ ∫ z, gaussianWeight z := integral_nonneg hγ_nn; positivity
    let τ : ℝ := δ / 4 / K ^ (1 / p); have hτ : 0 < τ := div_pos (by linarith) (by positivity)
    obtain ⟨f, hf_cd, _, hf_ap⟩ := exists_smooth_mollification_2d (d := m) (B₀ := B₀)
      (by dsimp [B₀]; linarith [Nat.cast_nonneg (α := ℝ) N]) (by simpa using (hgNc N).1)
      (fun z hz => by
        have hp' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        by_cases h1 : z.1 ∈ Ioo (-B₀) B₀
        · simp [gN, hβo (z.2 / ((N : ℝ) + 1)) fun hm => hz ⟨h1,
            by linarith [(lt_div_iff₀ hp').mp hm.1], by linarith [(div_lt_iff₀ hp').mp hm.2]⟩]
        · simp [gN, hβo (z.1 / ((N : ℝ) +
            1)) fun hm => h1
            ⟨by linarith [(lt_div_iff₀ hp').mp hm.1], by linarith [(div_lt_iff₀ hp').mp hm.2]⟩]) hτ
    have hfc : InAnisotropicCore gaussianWeight 0 m (ofReal p) f := ⟨hf_cd.of_le
      (WithTop.coe_le_coe.mpr le_top), fun α => by
      have ha : (α.1 : ℕ) = 0 := Fin.val_eq_zero α.1
      simpa only [ha] using ((mlpBw hγ_m hγ_nn hγ_int hp0 ((contDiff_mixedPartial_infty 0 α.2
        hf_cd).continuous.sub (cont1 (by simpa using (hgNc N).1 : ContDiff ℝ m _)
        (by omega)).continuous).aestronglyMeasurable
        hτ.le (hf_ap 0 α.2 (by omega))).1.add (by simpa only [ha] using (hgNc N).2 α)).ae_eq
        (ae_of_all _ fun _ => by simp)⟩
    have h1 : ‖anisotropicJetOfSmooth f hfc - anisotropicJetOfSmooth (gN N) (hgNc N)‖ < δ / 2 := by
      have hle : ‖anisotropicJetOfSmooth f hfc - anisotropicJetOfSmooth (gN N) (hgNc N)‖ ^ p ≤ (τ *
        K ^ (1 / p)) ^ p := by
        rw [hsub, mul_rpow hτ.le (by positivity), one_div, rpow_inv_rpow hKp.le hp0.ne']
        refine (sum_le_card_nsmul (Finset.univ : Finset (Fin (m + 1))) _ (τ ^ p * ∫ z,
          gaussianWeight z) fun j _ => (mlpBw hγ_m hγ_nn hγ_int hp0 ((contDiff_mixedPartial_infty 0
          j hf_cd).continuous.sub (cont1 (by simpa using (hgNc N).1 : ContDiff ℝ m _)
                (by omega)).continuous).aestronglyMeasurable hτ.le (hf_ap 0 j (by omega))).2).trans
                  ?_
        rw [card_fin, nsmul_eq_mul]; dsimp [K]; nlinarith [rpow_pos_of_pos hτ p]
      have h1' : ((τ * K ^ (1 / p)) ^ p) ^ (1 / p) = δ / 4 := by
        rw [one_div, rpow_rpow_inv (by positivity) hp0.ne', ← one_div]
        dsimp only [τ]; have := (rpow_pos_of_pos hKp (1 / p)).ne'; field_simp
      have := (rpow_le_rpow (by positivity) hle (one_div_nonneg.mpr hp0.le)).trans_eq h1'
      rw [one_div, rpow_rpow_inv (norm_nonneg _) hp0.ne'] at this; linarith
    have h2 : ‖anisotropicJetOfSmooth (gN N) (hgNc N) - anisotropicJetOfSmooth g hg‖ < δ / 2 := by
      have := rpow_lt_rpow (by positivity) hN (one_div_pos.mpr hp0)
      rwa [one_div, rpow_rpow_inv (norm_nonneg _) hp0.ne', rpow_rpow_inv (by positivity) hp0.ne']
        at this
    refine ⟨f, hfc, hf_cd, ?_⟩
    have := norm_add_le (anisotropicJetOfSmooth f hfc - anisotropicJetOfSmooth (gN N) (hgNc N))
      (anisotropicJetOfSmooth (gN N) (hgNc N) - anisotropicJetOfSmooth g hg)
    rw [sub_add_sub_cancel] at this; linarith
  have hmaps : ∀ U ∈ anisotropicSobolevSpace gaussianWeight 0 m (ofReal p),
      amS U ∈ anisotropicSobolevSpace gaussianWeight 1 m (ofReal p) := fun U hU => by
    rw [memAnI, Metric.mem_closure_iff] at hU ⊢; intro ε hε; let δ : ℝ := ε / (2 * (‖amS‖ + 1))
    have hδ : 0 < δ := div_pos hε (by have := norm_nonneg amS; positivity)
    obtain ⟨_, ⟨g, hg, rfl⟩, hUg⟩ := hU δ hδ; obtain ⟨f, hf, hf_cd, hfg⟩ := hdna g hg hδ
    refine ⟨amS (anisotropicJetOfSmooth f hf), hmps f hf hf_cd, ?_⟩
    rw [dist_eq_norm] at hUg ⊢; rw [← amS.map_sub]
    have huf : ‖U - anisotropicJetOfSmooth f hf‖ < 2 * δ := by
      have ht := norm_add_le (U - anisotropicJetOfSmooth g hg) (anisotropicJetOfSmooth g hg -
        anisotropicJetOfSmooth f hf)
      rw [sub_add_sub_cancel, norm_sub_rev (anisotropicJetOfSmooth g hg)] at ht; linarith
    have hAp : 0 < ‖amS‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    calc ‖amS (U - anisotropicJetOfSmooth f hf)‖ ≤ ‖amS‖ * ‖U - anisotropicJetOfSmooth f hf‖ :=
          amS.le_opNorm _
      _ < (‖amS‖ + 1) * (2 * δ) := (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left huf hAp)
      _ = ε := by
          dsimp only [δ]; rw [← mul_assoc, mul_comm _ 2, mul_div_cancel₀ _ (mul_pos two_pos
            hAp).ne']
  let S : anisotropicSobolevSpace gaussianWeight 0 m (ofReal p) →L[ℝ] anisotropicSobolevSpace
    gaussianWeight 1 m (ofReal p) := (amS.comp (anisotropicSobolevSpace gaussianWeight 0 m (ofReal
    p)).subtypeL).codRestrict (anisotropicSobolevSpace gaussianWeight 1 m (ofReal p)) (fun u =>
    hmaps u.1 u.2)
  let T := anisotropicPartialX gaussianWeight m (ofReal p); have hTS : T.comp S = .id ℝ _ :=
    ContinuousLinearMap.ext fun u => Subtype.ext (PiLp.ext fun α => by
      change (sFn u.1).ofLp (1, α.2) = u.1.ofLp α
      have h0 : α = (0, α.2) := Prod.ext (Fin.ext (Fin.val_eq_zero α.1)) rfl
      rw [h0]; rfl)
  have hSl : ‖S‖ ≤ (1 + C ^ p) ^ (1 / p) := ContinuousLinearMap.opNorm_le_bound _
    (by have := hC.1; positivity) fun u =>
      (amS.le_opNorm u.1).trans (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _
        (by have := hC.1; positivity) _) (norm_nonneg u))
  have hPid : (S.comp T).comp (S.comp T) = S.comp T :=
    ContinuousLinearMap.ext fun u => by change S ((T.comp S) (T u)) = S (T u); rw [hTS]; rfl
  have hPkr : LinearMap.ker (S.comp T).toLinearMap = LinearMap.ker T.toLinearMap := by
    ext u; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
    exact ⟨fun h => (congrArg (fun L => L (T u)) hTS).symm.trans ((congrArg T h).trans (map_zero
      T)), fun h => by rw [h, map_zero]⟩
  have hTl : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    ((anisotropicAmbientPartialX gaussianWeight m (ofReal p)).le_opNorm u.1).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg u))
  have hTq : ‖T‖ = 1 := by
    refine le_antisymm hTl (le_of_forall_pos_le_add fun δ hδ => ?_)
    by_cases hδ1 : 1 ≤ δ
    · linarith [norm_nonneg T]
    let r : ℝ := (1 - δ) ^ p; have hr1 : r < 1 := rpow_lt_one (by linarith) (by linarith) hp0
    obtain ⟨t, ht⟩ := exists_nat_gt ((r / (1 - r)) ^ (1 / p))
    have ht0 : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt (rpow_nonneg (div_nonneg (rpow_nonneg
      (by linarith) p) (by linarith)) _) ht
    obtain ⟨hmp, hIp, hvi, hvI, hvk, _⟩ := expLinJet hσ_m hσp hσi (1 + m) hp ht0.le
    have hvc : InAnisotropicCore gaussianWeight 1 m (ofReal p) (fun z => rexp ((t : ℝ) * z.1)) :=
      htan (gaus0 ▸ hvk)
    let u : anisotropicSobolevSpace gaussianWeight 1 m (ofReal p) := ⟨anisotropicJetOfSmooth _ hvc,
      (memAnI _).mpr (subset_closure ⟨_, hvc, rfl⟩)⟩
    have hcmp : ∀ (a : ℕ) (j : Fin (m + 1)) (hm' : MemLp (mixedPartial (a, j) (fun z => rexp ((t :
      ℝ) * z.1))) (ofReal p) (weightMeasure gaussianWeight)), ‖hm'.toLp _‖ ^ p = if (j : ℕ) = 0 then
      ((t : ℝ) ^ a) ^ p * (rexp ((p * (t : ℝ) / 2) ^ 2) *
          (∫ x : ℝ, rexp (-x ^ 2)) * ∫ y, σ y) else 0 := fun a j hm' => by
      rw [nrmLp hγ_m hγ_nn hp0]; split_ifs with hj
      · refine (integral_congr_ae (ae_of_all _ fun z => by
          rw [hmp, if_pos hj, gaus0, abs_mul, abs_of_pos (pow_pos ht0 a), mul_rpow (pow_pos ht0
            a).le (abs_nonneg _), mul_assoc])).trans
          ((integral_const_mul _ _).trans (congrArg _ hvI))
      · simp [hmp, hj, zero_rpow hp0.ne']
    have hup : ‖u‖ ^ p = (1 + (t : ℝ) ^ p) * (rexp ((p * (t : ℝ) / 2) ^ 2) * (∫ x : ℝ, rexp (-x ^
      2)) * ∫ y, σ y) := by
      change ‖u.1‖ ^ p = _; rw [PiLp.norm_eq_sum (by rwa [htr]), htr, one_div,
        rpow_inv_rpow (sum_nonneg fun _ _ => by positivity) hp0.ne',
        Fintype.sum_prod_type, Fin.sum_univ_two]
      have hs : ∀ a : Fin 2, ∑ j : Fin (m + 1), ‖(u.1.ofLp (a, j))‖ ^ p = ‖(u.1.ofLp (a, 0))‖ ^ p :=
        fun a => sum_eq_single 0 (fun j _ hj => (hcmp a j (hvc.2 (a, j))).trans (if_neg
        (Fin.ext_iff.not.mp hj))) (fun h => (h (Finset.mem_univ _)).elim)
      rw [hs 0, hs 1]; exact (congrArg₂ (· + ·) (hcmp 0 0 (hvc.2 (0, 0))) (hcmp 1 0 (hvc.2 (1,
        0)))).trans (by simp [add_mul])
    have hTup : ‖T u‖ ^ p = (t : ℝ) ^ p * (rexp ((p * (t : ℝ) / 2) ^ 2) * (∫ x : ℝ, rexp (-x ^ 2)) *
      ∫ y, σ y) := by
      change ‖(T u).1‖ ^ p = _; rw [PiLp.norm_eq_sum (by rwa [htr]), htr, one_div,
        rpow_inv_rpow (sum_nonneg fun _ _ => by positivity) hp0.ne',
        Fintype.sum_prod_type, Fin.sum_univ_one]
      exact (sum_eq_single 0 (fun j _ hj => (hcmp 1 j (hvc.2 (1, j))).trans (if_neg
        (Fin.ext_iff.not.mp hj))) (fun h => (h (Finset.mem_univ _)).elim)).trans ((hcmp 1 0 (hvc.2
        (1, 0))).trans (by simp))
    have hr0 : 0 ≤ r := rpow_nonneg (by linarith) p
    have htp : r < (t : ℝ) ^ p * (1 - r) := (div_lt_iff₀ (sub_pos.mpr hr1)).mp
      (by simpa only [one_div, rpow_inv_rpow (div_nonneg hr0 (sub_pos.mpr hr1).le) hp0.ne'] using
            rpow_lt_rpow (by positivity) ht hp0)
    have hop := rpow_le_rpow (norm_nonneg _) (T.le_opNorm u) hp0.le
    rw [mul_rpow (norm_nonneg T) (norm_nonneg u), hTup, hup, ← mul_assoc (‖T‖ ^ p)] at hop
    have hlt : r < ‖T‖ ^ p := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right
      ((mul_lt_mul_of_pos_right (show r * (1 + (t : ℝ) ^ p) < (t : ℝ) ^ p by linarith) hIp).trans_le
      hop) hIp.le) (add_nonneg zero_le_one (rpow_nonneg ht0.le p))
    have h1 := rpow_lt_rpow hr0 hlt (one_div_pos.mpr hp0)
    rw [one_div, rpow_rpow_inv (by linarith) hp0.ne', rpow_rpow_inv (norm_nonneg T) hp0.ne'] at h1
    linarith
  exact ⟨htan hg1, htan hg2, htan hg3, htan hg4, hext, fun w => ⟨S w, congrArg (fun L => L w) hTS⟩,
    hTq, S, hTS, hSl, hPid, hPkr⟩
/-- Exact sharp minimum `L^2` right-inverse norm `√(3 / 2)` on `W^{(1, m), 2}(ℝ², γ_2)`. -/
theorem anisotropicGaussian_l2_rightInverse_norm_isLeast (m : ℕ) [Fact (1 ≤ ofReal 2)] : IsLeast {K
    : ℝ | ∃ S : anisotropicSobolevSpace gaussianWeight 0 m (ofReal 2) →L[ℝ] anisotropicSobolevSpace
    gaussianWeight 1 m (ofReal 2), (anisotropicPartialX gaussianWeight m (ofReal 2)).comp S = .id ℝ
    _ ∧ K = ‖S‖} (√(3 / 2)) := by
  obtain ⟨_, _, _, _, _, _, _, S₀, hTS₀, hS₀_le, _, _⟩ := anisotropicGaussian_surjective_and_split m
    one_le_two hardy_gaussian_l2_isLeast.1
  have h32 : (1 + (1 / √2) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(3 / 2) := by
    rw [rpow_two, one_div, inv_pow, sq_sqrt zero_le_two, ← one_div, ← sqrt_eq_rpow]; norm_num
  rw [h32] at hS₀_le; let σ : ℝ → ℝ := fun y => rexp (-y ^ 2)
  have hσ_m : Measurable σ := (continuous_exp.comp ((continuous_id.pow 2).neg)).measurable
  have hσp : ∀ y, 0 < σ y := fun _ => exp_pos _
  have hσi : Integrable σ := (integrable_expPowerWeight two_pos).congr (ae_of_all _ fun y =>
    by simp [expPowerWeight, σ, sq_abs])
  have hγ_m : Measurable gaussianWeight := (continuous_exp.comp (((continuous_fst.pow 2).add
    (continuous_snd.pow 2)).neg)).measurable
  have hγ_nn : ∀ z, 0 ≤ gaussianWeight z := fun z => (gaussianWeight_pos z).le
  have hωi : Integrable (productWeight σ) := hσi.mul_prod hσi
  have hlb : ∀ S : anisotropicSobolevSpace gaussianWeight 0 m (ofReal 2) →L[ℝ]
    anisotropicSobolevSpace gaussianWeight 1 m (ofReal 2), (anisotropicPartialX gaussianWeight m
    (ofReal 2)).comp S = .id ℝ _ → √(3 / 2) ≤ ‖S‖ := fun S hTS => by
    refine l2_P7 hσ_m hσp hσi (norm_nonneg S) fun δ hδ => ?_
    have h1c : InAnisotropicCore gaussianWeight 0 m (ofReal 2) (fun _ => 1) :=
      ⟨contDiff_const, fun α => by
        rw [Fin.val_eq_zero α.1, mixe3, gaus0]; split_ifs
        · exact (memLp_productWeight_iff hσ_m hσp one_le_two aestronglyMeasurable_const).mpr
            (hωi.congr (ae_of_all _ fun z => by
              change productWeight σ z = |(1 : ℝ)| ^ (2 : ℝ) * productWeight σ z
              rw [abs_one, one_rpow, one_mul]))
        · exact MemLp.zero⟩
    let w : anisotropicSobolevSpace gaussianWeight 0 m (ofReal 2) := ⟨anisotropicJetOfSmooth _ h1c,
      (memAnI _).mpr (subset_closure ⟨_, h1c, rfl⟩)⟩
    have hI : 0 < ∫ z, productWeight σ z := integral_pos_of_pos₂ (fun z => mul_pos (exp_pos _) (hσp
      z.2)) hωi
    have hwn : ‖w‖ = (∫ z, productWeight σ z) ^ (1 / (2 : ℝ)) := by
      have h : ‖w.1‖ ^ (2 : ℝ) = ∫ z, productWeight σ z := by
        rw [PiLp.norm_eq_sum (by simp), toReal_ofReal zero_le_two, one_div,
          rpow_inv_rpow (sum_nonneg fun _ _ => by positivity) two_ne_zero,
          sum_eq_single (0, 0) (fun α _ hne => by
            have hj : (α.2 : ℕ) ≠ 0 := fun h0 => hne (Prod.ext (Fin.ext (Fin.val_eq_zero α.1))
              (Fin.ext h0))
            have h0 := nrmLp hγ_m hγ_nn two_pos (h1c.2 α); change ‖(w.1.ofLp α)‖ ^ (2 : ℝ) = _ at h0
            rw [h0]; simp [mixe3, hj])
            (fun hc => (hc (Finset.mem_univ _)).elim)]
        have h0 := nrmLp hγ_m hγ_nn two_pos (h1c.2 (0, 0))
        change ‖(w.1.ofLp (0, 0))‖ ^ (2 : ℝ) = _ at h0; rw [h0]; simp [mixe3, gaus0, σ]
      rw [← h, one_div]; exact (rpow_rpow_inv (norm_nonneg w) two_ne_zero).symm
    obtain ⟨_, ⟨v, hv, rfl⟩, hdv⟩ := Metric.mem_closure_iff.mp ((memAnI _).mp (S w).2) (min δ (δ *
      ‖w‖)) (lt_min hδ (mul_pos hδ (by rw [hwn]; positivity)))
    rw [dist_eq_norm, norm_sub_rev] at hdv
    have hvi : ∀ α : AnisotropicIndex 1 m, Integrable (fun z => mixedPartial (α.1, α.2) v z ^ 2 *
      productWeight σ z) := fun α => ((memLp_productWeight_iff hσ_m hσp one_le_two (cont1 hv.1
      (by omega)).continuous.aestronglyMeasurable).mp
        (gaus0 ▸ hv.2 α)).congr (ae_of_all _ fun z => by dsimp; rw [rpow_two, sq_abs])
    refine ⟨v, hv.1.of_le (Nat.cast_le.mpr (by omega)), hvi (0, 0), hvi (1, 0), ?_, ?_⟩
    · have hnv : ‖anisotropicJetOfSmooth v hv‖ ≤ (‖S‖ + δ) * ‖w‖ := by
        have ht := norm_add_le (S w).1 (anisotropicJetOfSmooth v hv - (S w).1); rw [add_sub_cancel]
          at ht
        have h1 : ‖(S w).1‖ ≤ ‖S‖ * ‖w‖ := S.le_opNorm w; linarith [hdv.le.trans (min_le_right _ _)]
      have hpir : ({((0 : Fin 2), (0 : Fin (m + 1))), (1, 0)} : Finset (AnisotropicIndex 1 m)).sum
        (fun α => ‖(anisotropicJetOfSmooth v hv).ofLp α‖ ^ (2 : ℝ)) ≤ ‖anisotropicJetOfSmooth v
            hv‖ ^ (2 : ℝ) := by
        rw [PiLp.norm_eq_sum (by simp), toReal_ofReal zero_le_two, one_div,
          rpow_inv_rpow (sum_nonneg fun _ _ => by positivity) two_ne_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          by positivity
      rw [sum_pair (by simp),
        show ‖(anisotropicJetOfSmooth v hv).ofLp (0, 0)‖ ^ (2 : ℝ) = _ from nrmLp hγ_m hγ_nn two_pos
          (hv.2 (0, 0)),
        show ‖(anisotropicJetOfSmooth v hv).ofLp (1, 0)‖ ^ (2 : ℝ) = _ from nrmLp hγ_m hγ_nn two_pos
          (hv.2 (1, 0))] at hpir
      simp_rw [Fin.val_zero, Fin.val_one, rpow_two, sq_abs, gaus0] at hpir
      exact hpir.trans ((pow_le_pow_left₀ (norm_nonneg _) hnv 2).trans_eq (by
        rw [mul_pow, hwn, ← rpow_two ((∫ z, _) ^ _), ← rpow_mul hI.le]; norm_num))
    · have hc1 : (S w).1.ofLp (1, 0) = w.1.ofLp (0, 0) :=
        congrArg (fun u => u.1.ofLp (0, 0)) (congrArg (fun L => L w) hTS)
      have hlp : (anisotropicJetOfSmooth v hv - (S w).1).ofLp (1, 0) = ((hv.2 (1, 0)).sub (h1c.2 (0,
        0))).toLp (fun z => partialX v z - 1) := Lp.ext_iff.mpr
        ((Lp.coeFn_sub _ _).trans (by
          change ((hv.2 (1, 0)).toLp _ : ℝ × ℝ → ℝ) - ((S w).1.ofLp (1, 0) : ℝ × ℝ → ℝ) =ᵐ[_] _
          rw [hc1]; exact ((MemLp.coeFn_toLp (hv.2 (1, 0))).sub (MemLp.coeFn_toLp (h1c.2 (0,
            0)))).trans
            ((EventuallyEq.of_eq (funext fun z => by
              simp [mixe3, mixedPartial_one_zero])).trans (MemLp.coeFn_toLp _).symm)))
      have hms : MemLp (fun z => partialX v z - 1) (ofReal 2) (weightMeasure gaussianWeight) :=
        ((hv.2 (1, 0)).sub (h1c.2 (0, 0))).ae_eq (EventuallyEq.of_eq (funext fun z => by
          simp [mixe3, mixedPartial_one_zero]))
      have hnr := nrmLp hγ_m hγ_nn two_pos hms
      have hlp' : (anisotropicJetOfSmooth v hv - (S w).1).ofLp (1, 0) = hms.toLp _ := hlp.trans
        (Lp.ext_iff.mpr ((MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm))
      rw [← hlp'] at hnr; simp_rw [rpow_two, sq_abs, gaus0] at hnr; rw [← gaus0]
      exact ((rpow_le_rpow (z := 1 / (2 : ℝ)) (integral_nonneg fun z => mul_nonneg (sq_nonneg _)
        (hγ_nn z)) (by simpa [gaus0] using hnr.symm.le) (by norm_num)).trans_eq
        (by rw [← rpow_two, one_div, rpow_rpow_inv (norm_nonneg _) two_ne_zero]; rfl)).trans
        (((PiLp.norm_apply_le _ (1, 0)).trans hdv.le).trans (min_le_left _ _))
  exact ⟨⟨S₀, hTS₀, (le_antisymm hS₀_le (hlb S₀ hTS₀)).symm⟩,
    by rintro _ ⟨S, hTS, rfl⟩; exact hlb S hTS⟩

end Mathoverflow139806

end
