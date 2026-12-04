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

@[expose] public section
set_option maxSynthPendingDepth 3

namespace Mathoverflow139806

open MeasureTheory Metric Set Filter Function Real

open Finset (range)
open ENNReal (ofReal)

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

/-- Product weight `ω(x, y) = exp(-x²) σ(y)` on `ℝ²` with horizontal Gaussian factor. -/
noncomputable def productWeight (σ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := rexp (-z.1 ^ 2) * σ z.2

/-- Weighted 1D Lebesgue measure `ρ(x) dx` on `ℝ`. -/
noncomputable def weightMeasure1D (ρ : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun x => ofReal (ρ
    x))

lemma mem_weightedSobolevSpace_iff {ω : ℝ × ℝ → ℝ} {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevJet
    ω k p) :
    u ∈ weightedSobolevSpace ω k p ↔ u ∈ closure (smoothJetRange ω k p) := by
  sorry

/-- Exact textbook weighted Sobolev `p`-norm identity on the smooth core `C^{k,p}(ℝ², ω)`. -/
theorem norm_jetOfSmooth_rpow {ω : ℝ × ℝ → ℝ} (hωm : Measurable ω) (hω0 : ∀ z, 0 ≤ ω z) (k : ℕ) {p :
    ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] {v : ℝ × ℝ → ℝ} (hv : InSmoothSobolevCore ω k (ofReal p)
    v) : ‖jetOfSmooth v hv‖ ^ p = ∑ α : MultiIndex k,
        ∫ z : ℝ × ℝ, |mixedPartial (α.1.1, α.1.2) v z| ^ p * ω z := by
  sorry

/-- Injectivity of the jet embedding on `C^{k,p}(ℝ², ω)` for any a.e. -/
lemma jetOfSmooth_injective {ω : ℝ × ℝ → ℝ} (hωm : Measurable ω) (hωp : ∀ᵐ z : ℝ × ℝ, 0 < ω z) {k :
    ℕ} {p : ℝ≥0∞} {u v : ℝ × ℝ → ℝ} (hu : InSmoothSobolevCore ω k p u) (hv : InSmoothSobolevCore ω k
    p v)
    (heq : jetOfSmooth u hu = jetOfSmooth v hv) : u = v := by
  sorry

/-- Uniqueness of the continuous linear extension `T : W^{k,p}(ℝ², ω) →L[ℝ] W^{k-1,q}(ℝ², ω)`. -/
theorem extendsPartialX_unique {ω : ℝ × ℝ → ℝ} {k : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {T₁ T₂ : weightedSobolevSpace ω k p →L[ℝ] weightedSobolevSpace ω (k - 1) q} (h₁ :
    ExtendsPartialX ω k p q T₁) (h₂ : ExtendsPartialX ω k p q T₂) :
    T₁ = T₂ := by
  sorry

/-- The canonical index shift `(a, b) ↦ (a + 1, b)` from `MultiIndex (k - 1)`. -/
def shiftXIndex {k : ℕ} (hk : 1 ≤ k) (α : MultiIndex (k - 1)) : MultiIndex k := ⟨(⟨(α.1.1 : ℕ) + 1,
    Nat.succ_lt_succ (Nat.lt_of_lt_of_le α.1.1.2 (Nat.sub_add_cancel hk).le)⟩, ⟨(α.1.2 : ℕ),
    Nat.lt_of_lt_of_le α.1.2.2 (Nat.succ_le_succ (Nat.sub_le k 1))⟩), Nat.le_trans
    (Nat.add_right_comm (α.1.1 : ℕ) 1 (α.1.2 : ℕ) ▸ Nat.succ_le_succ α.2) (Nat.sub_add_cancel
    hk).le⟩

lemma ambientPartialX_bound (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u :
    SobolevJet ω k p) :
    ‖(WithLp.toLp p fun α => u.ofLp (shiftXIndex hk α) : SobolevJet ω (k - 1) p)‖ ≤ 1 * ‖u‖ := by
  sorry

/-- Ambient bounded linear differentiation operator `J ↦ (J_{(a+1, b)})_{a+b ≤ k-1}` of norm. -/
noncomputable def ambientPartialX (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevJet ω k p →L[ℝ] SobolevJet ω (k - 1) p :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp p fun α => u.ofLp (shiftXIndex hk α)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (ambientPartialX_bound ω hk p)

lemma ambientPartialX_maps_sobolev (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] {u
    : SobolevJet ω k p} (hu : u ∈ weightedSobolevSpace ω k p) :
    ambientPartialX ω hk p u ∈ weightedSobolevSpace ω (k - 1) p := by
  sorry

/-- Canonical bounded linear operator `T = ∂_x : W^{k,p}(ℝ², ω) →L[ℝ] W^{k-1,p}(ℝ², ω)`. -/
noncomputable def partialXOperator (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    weightedSobolevSpace ω k p →L[ℝ] weightedSobolevSpace ω (k - 1) p :=
  ((ambientPartialX ω hk p).comp (weightedSobolevSpace ω k p).subtypeL).codRestrict
    (weightedSobolevSpace ω (k - 1) p) (fun u => ambientPartialX_maps_sobolev ω hk p u.2)

lemma partialXOperator_extends (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ExtendsPartialX ω k p p (partialXOperator ω hk p) := by
  sorry

lemma norm_partialXOperator_le_one (ω : ℝ × ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖partialXOperator ω hk p‖ ≤ 1 := by
  sorry

/-- Exact identification of the order-`0` completion. -/
theorem weightedSobolevSpace_zero_eq_top {ω : ℝ × ℝ → ℝ} (hωi : Integrable ω) {q : ℝ≥0∞} [Fact (1 ≤
    q)] (hqt : q ≠ ⊤) :
    weightedSobolevSpace ω 0 q = ⊤ := by
  sorry

/-- Super-exponential 1D weight `ρ_α(x) = exp(-|x|^α)` on `ℝ`. -/
noncomputable def expPowerWeight (α x : ℝ) : ℝ := rexp (-|x| ^ α)

/-- Two-sided Hardy integration operator `(S f)(x) = ∫ t in 0..x, f t` anchored at `0`. -/
noncomputable def hardyOp (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in 0..x, f t

/-- Valid constants `C ≥ 0` in the two-sided weighted `L^p(exp(-|x|^α))` Hardy inequality. -/
def hardyAdmissibleConstants (α p : ℝ) : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∀ f : ℝ → ℝ, AEStronglyMeasurable
    f → Integrable (fun x => |f x| ^ p * expPowerWeight α x) → Integrable (fun x => |hardyOp f x| ^
    p * expPowerWeight α x) ∧ (∫ x, |hardyOp f x| ^ p * expPowerWeight α x) ^ (1 / p) ≤ C * (∫ x, |f
    x| ^ p * expPowerWeight α x) ^ (1 / p)}

lemma integrable_expPowerWeight {α : ℝ} (hα : 0 < α) : Integrable (expPowerWeight α) := by
  sorry

/-- Exact super-exponential membership threshold (`α > 1`). -/
theorem integrable_exp_expPowerWeight_iff {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) : (Integrable (fun x :
    ℝ => |x| ^ p * expPowerWeight α x) ∧ Integrable (fun x : ℝ => |rexp x| ^ p * expPowerWeight α
    x)) ↔ 1 < α := by
  sorry

lemma hardyOp_neg (f : ℝ → ℝ) (x : ℝ) : hardyOp f (-x) = -hardyOp (fun t => f (-t)) x := by
  sorry

/-- Exact Gamma evaluation of the half-line super-exponential integral. -/
theorem integral_Ioi_exp_neg_rpow_eq_gamma {α : ℝ} (hα : 0 < α) :
    ∫ x in Ioi (0 : ℝ), rexp (-x ^ α) = Gamma (1 + 1 / α) := by
  sorry

/-- Mill's ratio upper bound for `α ≥ 1`. -/
lemma mills_ratio_expPower_le {α t : ℝ} (hα : 1 ≤ α) (ht : 0 ≤ t) : ∫ x in Ioi t, rexp (-x ^ α) ≤
      (∫ s in Ioi (0 : ℝ), rexp (-s ^ α)) * rexp (-t ^ α) := by
  sorry

/-- Exact sharp two-sided `L^1(ℝ, exp(-|x|^α))` Hardy inequality (`α ≥ 1`). -/
theorem hardy_expPower_l1_isLeast {α : ℝ} (hα : 1 ≤ α) :
    IsLeast (hardyAdmissibleConstants α 1) (Gamma (1 + 1 / α)) := by
  sorry

/-- Exact sharp two-sided `L^1` Gaussian Hardy constant. -/
theorem hardy_gaussian_l1_isLeast : IsLeast (hardyAdmissibleConstants 2 1) (√π / 2) := by
  sorry

/-- Exact sharp two-sided `L^1` Laplace Hardy constant. -/
theorem hardy_laplace_l1_isLeast : IsLeast (hardyAdmissibleConstants 1 1) 1 := by
  sorry

/-- Exact half-line `L^2` Gaussian Hardy-Ornstein-Uhlenbeck remainder identity. -/
theorem hardy_gaussian_l2_remainder_Ioi {f : ℝ → ℝ} (hfm : AEStronglyMeasurable f) (hf :
    IntegrableOn (fun x => (f x) ^ 2 * rexp (-x ^ 2)) (Ioi 0)) : IntegrableOn (fun x => (hardyOp f
    x) ^ 2 * rexp (-x ^ 2)) (Ioi 0) ∧ IntegrableOn (fun x => (f x - hardyOp f x / x) ^ 2 * rexp (-x
    ^ 2)) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), (f x) ^ 2 * rexp (-x ^ 2) = 2 * (∫ x in Ioi (0 : ℝ),
    (hardyOp f x) ^ 2 * rexp (-x ^ 2)) +
          ∫ x in Ioi (0 : ℝ), (f x - hardyOp f x / x) ^ 2 * rexp (-x ^ 2) := by
  sorry

theorem hardy_gaussian_l2_isLeast : IsLeast (hardyAdmissibleConstants 2 2) (1 / √2) := by
  sorry

/-- Complete `iff` classification of extremizers of the two-sided `L^2` Gaussian Hardy. -/
theorem hardy_gaussian_l2_equality_iff {f : ℝ → ℝ} (hfm : AEStronglyMeasurable f) (hf : Integrable
    (fun x => (f x) ^ 2 * rexp (-x ^ 2))) : ∫ x, (hardyOp f x) ^ 2 * rexp (-x ^ 2) = (1 / 2) * ∫ x,
    (f x) ^ 2 * rexp (-x ^ 2) ↔ ∃ c₁ c₂ : ℝ, (∀ᵐ x ∂(volume.restrict (Ioi 0)), f x = c₁) ∧
        (∀ᵐ x ∂(volume.restrict (Iio 0)), f x = c₂) := by
  sorry

/-- Unified explicit two-sided super-exponential `L^p` Hardy inequality (`α ≥ 1`, `1 ≤ p < ∞`). -/
theorem hardy_expPower_lp_mem {α p : ℝ} (hα : 1 ≤ α) (hp : 1 ≤ p) :
    p ^ (1 / α) * Gamma (1 + 1 / α) ∈ hardyAdmissibleConstants α p := by
  sorry

/-- Exact sharp two-sided `L^p` Laplace Hardy constant (`α = 1`). -/
theorem hardy_laplace_lp_isLeast {p : ℝ} (hp : 1 ≤ p) :
    IsLeast (hardyAdmissibleConstants 1 p) p := by
  sorry

/-- Exact super-exponential two-sided `L^p` Hardy threshold (`α ≥ 1`). -/
theorem hardy_expPower_lp_nonempty_iff {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) :
    (hardyAdmissibleConstants α p).Nonempty ↔ 1 ≤ α := by
  sorry

/-- Surjective enumeration of the rational numbers in `ℝ` (using countability of `ℚ`). -/
noncomputable def ratSeq (n : ℕ) : ℝ := (((exists_surjective_nat ℚ).choose n : ℚ) : ℝ)

lemma exists_ratSeq_mem_Ioo {a b : ℝ} (hab : a < b) : ∃ n : ℕ, ratSeq n ∈ Ioo a b := by
  sorry

/-- Borel-measurable dense-rational singularity series. -/
noncomputable def spikeSeries (s y : ℝ) : ℝ≥0∞ := ∑' n : ℕ, ofReal ((2 : ℝ) ^ (-(s + 2) * ((n : ℝ) +
    1))) * (ofReal (|y - ratSeq n| ^ s))⁻¹

/-- Everywhere strictly positive Borel tangential factor `σ_s : ℝ → (0, ∞)` dominated. -/
noncomputable def spikeFactor (s y : ℝ) : ℝ := if spikeSeries s y = ⊤ then rexp (-y ^ 2) else rexp
    (-y ^ 2) / (1 + (spikeSeries s y).toReal)

/-- Everywhere strictly positive Borel planar product weight. -/
noncomputable def spikeProductWeight (s : ℝ) (z : ℝ × ℝ) : ℝ := productWeight (spikeFactor s) z

lemma measurable_spikeSeries (s : ℝ) : Measurable (spikeSeries s) := by
  sorry

lemma measurable_spikeFactor (s : ℝ) : Measurable (spikeFactor s) := by
  sorry

lemma measurable_spikeProductWeight (s : ℝ) : Measurable (spikeProductWeight s) := by
  sorry

lemma spikeFactor_pos (s y : ℝ) : 0 < spikeFactor s y := by
  sorry

lemma spikeFactor_le_exp (s y : ℝ) : spikeFactor s y ≤ rexp (-y ^ 2) := by
  sorry

lemma spikeProductWeight_pos (s : ℝ) (z : ℝ × ℝ) : 0 < spikeProductWeight s z := by
  sorry

lemma spikeProductWeight_le_gaussian (s : ℝ) (z : ℝ × ℝ) :
    spikeProductWeight s z ≤ gaussianWeight z := by
  sorry

lemma integrable_spikeFactor (s : ℝ) : Integrable (spikeFactor s) := by
  sorry

lemma integrable_spikeProductWeight (s : ℝ) : Integrable (spikeProductWeight s) := by
  sorry

/-- Borel-Cantelli almost-everywhere finiteness of `spikeSeries s` for every `s ≥ 0`. -/
lemma ae_spikeSeries_ne_top {s : ℝ} (hs : 0 ≤ s) : ∀ᵐ y : ℝ, spikeSeries s y ≠ ⊤ := by
  sorry

/-- Pointwise a.e. -/
lemma ae_spikeFactor_le {s : ℝ} (hs : 0 < s) : ∀ᵐ y : ℝ, ∀ n : ℕ,
      spikeFactor s y ≤ (2 : ℝ) ^ ((s + 2) * ((n : ℝ) + 1)) * |y - ratSeq n| ^ s := by
  sorry

/-- Local non-integrability of `(spikeFactor s y)^{-1/(p-1)}` on every nonempty open interval. -/
theorem lintegral_spikeFactor_inv_eq_top {s p : ℝ} (hp : 1 < p) (hsp : p - 1 ≤ s) {a b : ℝ} (hab : a
    < b) :
    ∫⁻ y in Ioo a b, ofReal ((spikeFactor s y) ^ (-1 / (p - 1))) = ⊤ := by
  sorry

/-- Spike-centered smooth interval cutoff lemma. -/
lemma exists_spike_cutoff {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) {a b η ε : ℝ} (hη0 : 0 < η) (hη
    : 2 * η < b - a) (hε : 0 < ε) : ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ y ∉ Ioo a b, χ y = 0) ∧
    (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y ∈ Icc (a + η) (b - η), χ y = 1) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ k → ∫ y, |deriv^[r] χ y| ^ p * spikeFactor ((k : ℝ) * p) y < ε) := by
  sorry

/-- Horizontal Hardy integration `(S_x f)(x, y) = ∫ t in 0..x, f(t, y)` on `ℝ²`. -/
noncomputable def planarHardy (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := hardyOp (fun t => f (t, z.2)) z.1

/-- Pointwise-to-`L^p` planar Gaussian Hardy estimate on `ℝ²` with any positive measurable. -/
lemma planarHardy_bound {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) {p C : ℝ} (hp : 1 ≤ p)
    (hC : C ∈ hardyAdmissibleConstants 2 p) {f : ℝ × ℝ → ℝ} (hfm : AEStronglyMeasurable f) (hf :
    Integrable (fun z => |f z| ^ p * productWeight σ z)) : AEStronglyMeasurable (planarHardy f) ∧
    Integrable (fun z => |planarHardy f z| ^ p * productWeight σ z) ∧ ∫ z, |planarHardy f z| ^ p *
    productWeight σ z ≤ C ^ p * ∫ z, |f z| ^ p * productWeight σ z := by
  sorry

/-- Smooth symmetric plateau bump `η ∈ C_c^∞(c - 2δ, c + 2δ)` with `0 ≤ η ≤ 1` and `η = 1`. -/
lemma exists_smooth_plateau_bump (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧
    (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧ (∀ t ∈ Icc (c - δ) (c + δ), η t = 1) ∧
      (∀ t ∉ Ioo (c - 2 * δ) (c + 2 * δ), η t = 0) := by
  sorry

/-- Abstract `k`-th order Kufner-Opic vanishing-derivative cutoff property. -/
def HasVanishingDerivativeCutoffs (σ : ℝ → ℝ) (k : ℕ) (p : ℝ) : Prop := ∀ {a b η ε : ℝ}, 0 < η → 2 *
    η < b - a → 0 < ε → ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ y ∉ Ioo a b, χ y = 0) ∧ (∀ y, 0 ≤ χ
    y ∧ χ y ≤ 1) ∧ (∀ y ∈ Icc (a + η) (b - η), χ y = 1) ∧ (∀ r : ℕ, 1 ≤ r → r ≤ k → ∫ y, |deriv^[r]
    χ y| ^ p * σ y < ε)

lemma hasVanishingDerivativeCutoffs_spikeFactor {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) :
    HasVanishingDerivativeCutoffs (spikeFactor ((k : ℝ) * p)) k p := by
  sorry

/-- General all-order right-inverse theorem for degenerate product weights. -/
theorem productWeight_rightInverse_of_cutoffs {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y)
    (hσi : Integrable σ) {k : ℕ} (hk : 1 ≤ k) {p C : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] (hC : C ∈
    hardyAdmissibleConstants 2 p) (hcut : HasVanishingDerivativeCutoffs σ k p) : ‖partialXOperator
    (productWeight σ) hk (ofReal p)‖ = 1 ∧ ∃ R : weightedSobolevSpace (productWeight σ) (k - 1)
    (ofReal p) →L[ℝ] weightedSobolevSpace (productWeight σ) k (ofReal p), (partialXOperator
    (productWeight σ) hk (ofReal p)).comp R = .id ℝ _ ∧ ‖R‖ ≤ (1 + C ^ p) ^ (1 / p) := by
  sorry

/-- Smooth-core membership of the four generators `x`, `exp x`, `y`, `exp y`. -/
lemma generators_inSmoothSobolevCore_productWeight {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 <
    σ y) (hσi : Integrable σ) (k : ℕ) {p : ℝ} (hp : 1 ≤ p) (hyt : Integrable (fun y => |y| ^ p * σ
    y)) (het : Integrable (fun y => |rexp y| ^ p * σ y)) : InSmoothSobolevCore (productWeight σ) k
    (ofReal p) (fun z => z.1) ∧ InSmoothSobolevCore (productWeight σ) k (ofReal p) (fun z => rexp
    z.1) ∧ InSmoothSobolevCore (productWeight σ) k (ofReal p) (fun z => z.2) ∧
      InSmoothSobolevCore (productWeight σ) k (ofReal p) (fun z => rexp z.2) := by
  sorry

/-- All-order affirmative resolution (every `k ≥ 1`, every real `1 ≤ p < ∞`, `q = p`). -/
theorem admissibleWeightedSobolev_spikeProductWeight {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ofReal p)] : AdmissibleWeightedSobolev (spikeProductWeight ((k : ℝ) * p)) k (ofReal
    p) (ofReal p) ∧ ‖partialXOperator (spikeProductWeight ((k : ℝ) * p)) hk (ofReal p)‖ = 1 ∧ ∃ R :
    weightedSobolevSpace (spikeProductWeight ((k : ℝ) * p)) (k - 1) (ofReal p) →L[ℝ]
    weightedSobolevSpace (spikeProductWeight ((k : ℝ) * p)) k (ofReal p), (partialXOperator
    (spikeProductWeight ((k : ℝ) * p)) hk (ofReal p)).comp R = .id ℝ _ ∧
        ‖R‖ ≤ (1 + (p ^ (1 / (2 : ℝ)) * (√π / 2)) ^ p) ^ (1 / p) := by
  sorry

/-- Exact sharp minimum `L^2` right-inverse operator norm `√(3 / 2)` (all orders `k ≥ 1`). -/
theorem spikeProductWeight_l2_rightInverse_norm_isLeast {k : ℕ} (hk : 1 ≤ k) [Fact (1 ≤ ofReal 2)] :
    IsLeast {K : ℝ | ∃ R : weightedSobolevSpace (spikeProductWeight ((k : ℝ) * 2)) (k - 1) (ofReal
    2) →L[ℝ] weightedSobolevSpace (spikeProductWeight ((k : ℝ) * 2)) k (ofReal 2), (partialXOperator
    (spikeProductWeight ((k : ℝ) * 2)) hk (ofReal 2)).comp R = .id ℝ _ ∧ K = ‖R‖} (√(3 / 2)) := by
  sorry

/-- Canonical isometric identification between the abstract Cauchy completion. -/
theorem weightedSobolevSpace_completion_isometryEquiv (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤
    p)] :
    Nonempty (UniformSpace.Completion (smoothJetRange ω k p) ≃ᵢ weightedSobolevSpace ω k p) := by
  sorry

/-- All-order integer affirmative theorem. -/
theorem mathoverflow_139806_exists (k p : ℕ) (hk : 1 ≤ k) (hp : 1 ≤ p) : ∃ ω : ℝ × ℝ → ℝ, Measurable
    ω ∧ (∀ z : ℝ × ℝ, 0 < ω z) ∧ (∀ z : ℝ × ℝ, ω z ≤ gaussianWeight z) ∧ @AdmissibleWeightedSobolev
    ω k (p : ℝ≥0∞) (p : ℝ≥0∞) ⟨Nat.one_le_cast.mpr hp⟩ ⟨Nat.one_le_cast.mpr hp⟩ := by
  sorry

/-- Main affirmative resolution of MathOverflow 139806. -/
theorem mathoverflow_139806_main : ∃ (ω : ℝ × ℝ → ℝ) (k p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q), 1 ≤ k ∧
    Measurable ω ∧ (∀ z : ℝ × ℝ, 0 < ω z) ∧ @AdmissibleWeightedSobolev ω k (p : ℝ≥0∞) (q : ℝ≥0∞)
          ⟨Nat.one_le_cast.mpr hp⟩ ⟨Nat.one_le_cast.mpr hq⟩ := by
  sorry

/-- Local Kufner-Opic `B_p` condition (`1 ≤ p < ∞`) for a planar weight `ω` on some nonempty. -/
def HasLocalBpCondition (ω : ℝ × ℝ → ℝ) (p : ℝ) : Prop := ∃ x₁ x₂ y₁ y₂ : ℝ, x₁ < x₂ ∧ y₁ < y₂ ∧ ((p
    = 1 → ∃ c : ℝ, 0 < c ∧ ∀ᵐ z ∂(volume.restrict (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂)), c ≤ ω z) ∧ (1 < p → ∫⁻
    z in Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, ofReal ((ω z) ^ (-1 / (p - 1))) < ⊤))

/-- Universal local `B_p` no-go theorem (all `k ≥ 1`, all `1 ≤ p, q < ∞`). -/
theorem not_admissibleWeightedSobolev_of_localBp {ω : ℝ × ℝ → ℝ} (hωm : Measurable ω) (hω0 : ∀ z, 0
    ≤ ω z) (hωp : ∀ᵐ z : ℝ × ℝ, 0 < ω z) {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    [Fact (1 ≤ ofReal p)] [Fact (1 ≤ ofReal q)] (hbp : HasLocalBpCondition ω p) :
    ¬AdmissibleWeightedSobolev ω k (ofReal p) (ofReal q) := by
  sorry

/-- Every continuous, everywhere strictly positive planar weight `ω : ℝ × ℝ → ℝ` satisfies. -/
lemma hasLocalBpCondition_of_continuous_pos {ω : ℝ × ℝ → ℝ} (hω_cont : Continuous ω) (hωp : ∀ z, 0 <
    ω z) (p : ℝ) :
    HasLocalBpCondition ω p := by
  sorry

/-- No continuous positive weight works (symmetric or asymmetric). -/
theorem not_admissibleWeightedSobolev_of_continuous_pos {ω : ℝ × ℝ → ℝ} (hω_cont : Continuous ω)
    (hωp : ∀ z, 0 < ω z) {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) [Fact (1 ≤ ofReal
    p)] [Fact (1 ≤ ofReal q)] : ¬AdmissibleWeightedSobolev ω k (ofReal p) (ofReal q) := by
  sorry

/-- Failure of the planar Gaussian weight `exp(-(x² + y²))`. -/
theorem not_admissibleWeightedSobolev_gaussian {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤
    q) [Fact (1 ≤ ofReal p)] [Fact (1 ≤ ofReal q)] : ¬AdmissibleWeightedSobolev gaussianWeight k
    (ofReal p) (ofReal q) := by
  sorry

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
  sorry

/-- Constructive Kufner-Opic vanishing-derivative cutoffs from everywhere local. -/
lemma hasVanishingDerivativeCutoffs_one_of_lintegral_top {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀
    y, 0 < σ y) (hσi : Integrable σ) {p : ℝ} (hp : 1 < p) (hdiv : ∀ a b : ℝ, a < b → ∫⁻ y in Ioo a
    b, ofReal ((σ y) ^ (-1 / (p - 1))) = ⊤) :
    HasVanishingDerivativeCutoffs σ 1 p := by
  sorry

/-- Exact Kufner-Opic necessary and sufficient criterion for product weights. -/
theorem productWeight_admissible_iff {σ : ℝ → ℝ} (hσm : Measurable σ) (hσp : ∀ y, 0 < σ y) (hσi :
    Integrable σ) {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ofReal p)] (hyt : Integrable (fun y => |y| ^ p * σ
    y)) (het : Integrable (fun y => |rexp y| ^ p * σ y)) : AdmissibleWeightedSobolev (productWeight
    σ) 1 (ofReal p) (ofReal p) ↔ ∀ a b : ℝ, a < b →
        ∫⁻ y in Ioo a b, ofReal ((σ y) ^ (-1 / (p - 1))) = ⊤ := by
  sorry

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
  sorry

/-- Exact `q = p` uniqueness corollary. -/
theorem admissibleWeightedSobolev_spikeProductWeight_iff_eq {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (hp : 1 ≤
    p) (hq : 1 ≤ q) [Fact (1 ≤ ofReal p)] [Fact (1 ≤ ofReal q)] : AdmissibleWeightedSobolev
    (spikeProductWeight ((k : ℝ) * p)) k (ofReal p) (ofReal q) ↔ q = p := by
  sorry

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

lemma anisotropicAmbientPartialX_bound (ω : ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u :
    AnisotropicJet ω 1 m p) : ‖(WithLp.toLp p fun α : AnisotropicIndex 0 m => u.ofLp (1, α.2) :
    AnisotropicJet ω 0 m p)‖ ≤ 1 * ‖u‖ := by
  sorry

noncomputable def anisotropicAmbientPartialX (ω : ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AnisotropicJet ω 1 m p →L[ℝ] AnisotropicJet ω 0 m p :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp p fun α => u.ofLp (1, α.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (anisotropicAmbientPartialX_bound ω m p)

lemma inAnisotropicCore_partialX {ω : ℝ × ℝ → ℝ} {m : ℕ} {p : ℝ≥0∞} {v : ℝ × ℝ → ℝ} (hv :
    InAnisotropicCore ω 1 m p v) : InAnisotropicCore ω 0 m p (partialX v) := by
  sorry

lemma anisotropicAmbientPartialX_maps (ω : ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {u :
    AnisotropicJet ω 1 m p} (hu : u ∈ anisotropicSobolevSpace ω 1 m p) :
    anisotropicAmbientPartialX ω m p u ∈ anisotropicSobolevSpace ω 0 m p := by
  sorry

/-- Canonical bounded linear operator `∂_x : W^{(1, m), p}(ℝ², ω) →L[ℝ] W^{(0, m), p}(ℝ², ω)`. -/
noncomputable def anisotropicPartialX (ω : ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    anisotropicSobolevSpace ω 1 m p →L[ℝ] anisotropicSobolevSpace ω 0 m p :=
  ((anisotropicAmbientPartialX ω m p).comp (anisotropicSobolevSpace ω 1 m p).subtypeL).codRestrict
    (anisotropicSobolevSpace ω 0 m p) (fun u => anisotropicAmbientPartialX_maps ω m p u.2)

/-- Distributional regularity of `W^{(a, b), p}(ℝ², γ_2)`. -/
theorem anisotropicGaussian_weakDerivatives (a b : ℕ) {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ofReal p)] (u
    : anisotropicSobolevSpace gaussianWeight a b (ofReal p)) (α : AnisotropicIndex a b) :
    IsWeakMixedPartial (α.1, α.2) ((u : AnisotropicJet gaussianWeight a b (ofReal p)).ofLp (0, 0))
      ((u : AnisotropicJet gaussianWeight a b (ofReal p)).ofLp α) := by
  sorry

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
  sorry

/-- Exact sharp minimum `L^2` right-inverse norm `√(3 / 2)` on `W^{(1, m), 2}(ℝ², γ_2)`. -/
theorem anisotropicGaussian_l2_rightInverse_norm_isLeast (m : ℕ) [Fact (1 ≤ ofReal 2)] : IsLeast {K
    : ℝ | ∃ S : anisotropicSobolevSpace gaussianWeight 0 m (ofReal 2) →L[ℝ] anisotropicSobolevSpace
    gaussianWeight 1 m (ofReal 2), (anisotropicPartialX gaussianWeight m (ofReal 2)).comp S = .id ℝ
    _ ∧ K = ‖S‖} (√(3 / 2)) := by
  sorry

end Mathoverflow139806

end
