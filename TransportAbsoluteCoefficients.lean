import TransportGeometricCoefficients
import ProjectionAmplitudeUniform
import TransportPhysicalCalculus

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set
open scoped Topology ContDiff

namespace RadialPower.Geometric

open Matching ProjectionCell Matching.C1Algebra

private theorem absolute_prefactor_curve_bound
    {a ell : ℝ → ℝ} {q c B F p M : ℝ}
    (ha : ∀ t, 0 < a t)
    (hq : 0 < q) (hp : 0 < p)
    (hc : 0 ≤ c) (hcB : c ≤ B)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hM : 0 ≤ M)
    (_hell : DifferentiableAt ℝ ell 0)
    (hdell : ‖fderiv ℝ ell 0‖ ≤ M)
    (hlog : HasFDerivAt (fun t => Real.log (a t))
      (c • fderiv ℝ ell 0) 0)
    (hvalue : a 0 / q ≤ F / p) :
    BoundAt (fun t => a t / q) 0 (F * (1 + B * M) / p) := by
  have heq : (fun t => Real.exp (Real.log (a t))) = a := by
    funext t
    exact Real.exp_log (ha t)
  have hexp := hlog.exp
  rw [heq] at hexp
  have hh := hexp.const_mul q⁻¹
  have hfun : (fun t => q⁻¹ * a t) = (fun t => a t / q) := by
    funext t
    simp only [div_eq_mul_inv, mul_comm]
  rw [hfun] at hh
  have hv : 0 ≤ a 0 / q := (div_pos (ha 0) hq).le
  have hFM : 0 ≤ F / p := div_nonneg hF hp.le
  have hcm : c * ‖fderiv ℝ ell 0‖ ≤ B * M :=
    mul_le_mul hcB hdell (norm_nonneg _) hB
  have htarget :
      F / p * (1 + B * M) = F * (1 + B * M) / p := by
    ring
  refine ⟨hh.differentiableAt, ?_, ?_⟩
  · rw [abs_of_nonneg hv]
    calc
      a 0 / q ≤ F / p := hvalue
      _ ≤ F / p * (1 + B * M) := by
        nlinarith [mul_nonneg hB hM]
      _ = _ := htarget
  · rw [hh.fderiv]
    simp only [norm_smul, Real.norm_eq_abs,
      Real.exp_log (ha 0),
      abs_of_pos (inv_pos.mpr hq),
      abs_of_pos (ha 0), abs_of_nonneg hc]
    calc
      q⁻¹ * (a 0 * (c * ‖fderiv ℝ ell 0‖)) =
          (a 0 / q) * (c * ‖fderiv ℝ ell 0‖) := by ring
      _ ≤ (F / p) * (B * M) :=
        mul_le_mul hvalue hcm
          (mul_nonneg hc (norm_nonneg _)) hFM
      _ ≤ (F / p) * (1 + B * M) := by nlinarith
      _ = _ := htarget

theorem uniform_actual_absolute_coefficient_curves
    {k₀ k₁ m l u E M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hE : 0 ≤ E) (hM : 0 ≤ M) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧
      ∀ p κ : ℝ, P ≤ p → κ ∈ Set.Icc k₀ k₁ →
      ∀ n : ℕ, ∀ z : ℝ → Fin n → ℝ × ℝ,
      DifferentiableAt ℝ z 0 →
      (∀ j, |(z 0 j).1| ≤ E ∧ |(z 0 j).2| ≤ E) →
      ‖deriv z 0‖ ≤ M →
      ∀ j : Fin n,
        BoundAt
          (fun t =>
            (amplitudeU p (κ*p)
              (p*concentrationRate κ + (z t j).1) / (κ*p)) *
              (shiftedCoefficient p κ (z t j).2).1.1)
          0 (C/p) ∧
        BoundAt
          (fun t =>
            (amplitudeV p (κ*p)
              (p*concentrationRate κ + (z t j).1) / p) *
              (shiftedCoefficient p κ (z t j).2).1.2)
          0 (C/p) := by
  obtain ⟨P₁, D, _hP₁, hD, hmass⟩ :=
    uniform_actual_geometric_coefficient_curves hJ hk₀ hk hE hM
  obtain ⟨P₂, A, F, _hP₂, _hA, hF, hpref⟩ :=
    actual_amplitudes_uniform_prefactors hk₀ hk
      (by norm_num : (0 : ℝ) ≤ 1/2) hE
  obtain ⟨P₃, B, _hP₃, hB, hexponents⟩ :=
    scaling_exponents_uniform hk₀ hk
  let K : ℝ := F * (1 + B * M)
  let C : ℝ := 2 * K * D
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨max 2 (max P₁ (max P₂ P₃)), C, ?_, hC, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  intro p κ hp hκ n z hz hz₀ hdz j
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hp
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hpP₁ : P₁ ≤ p :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpP₂ : P₂ ≤ p :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpP₃ : P₃ ≤ p :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hκ0 : 0 < κ := hk₀.trans_le hκ.1
  have hq0 : 0 < κ * p := mul_pos hκ0 hp0
  have hrate : concentrationRate κ ≤ (1/2 : ℝ) :=
    (concentrationRate_compact_bounds hk₀ hκ).2.2
  obtain ⟨_hp, _hq, _hu, _hv, _hU, _hV, hvalueU, hvalueV⟩ :=
    hpref p κ (concentrationRate κ) (z 0 j).1
      hpP₂ hκ hrate (hz₀ j).1
  obtain ⟨hcU, hcV, hbU, hbV⟩ := hexponents p κ hpP₃ hκ
  have hdiv : B / p ≤ B := div_le_self hB.le hp1
  have hdzF : ‖fderiv ℝ z 0‖ ≤ M := by
    rw [← norm_deriv_eq_norm_fderiv]
    exact hdz
  let Q : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.proj j)
  have hQ : ‖Q‖ ≤ 1 := by
    apply Q.opNorm_le_bound (by norm_num)
    intro v
    change ‖(v j).1‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using
      (norm_fst_le (v j)).trans (norm_le_pi_norm v j)
  have hcoord := Q.hasFDerivAt.comp 0 hz.hasFDerivAt
  have hell : DifferentiableAt ℝ (fun t => (z t j).1) 0 :=
    hcoord.differentiableAt
  have hdell : ‖fderiv ℝ (fun t => (z t j).1) 0‖ ≤ M := by
    change ‖fderiv ℝ (Q ∘ z) 0‖ ≤ M
    rw [hcoord.fderiv]
    calc
      _ ≤ ‖Q‖ * ‖fderiv ℝ z 0‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * M :=
        mul_le_mul hQ hdzF (norm_nonneg _) (by norm_num)
      _ = M := one_mul _
  have hL := hell.hasFDerivAt.const_add (p * concentrationRate κ)
  obtain ⟨hlogU, hlogV⟩ :=
    amplitude_log_hasFDerivAt hL p (κ*p)
  have hlogU' :
      HasFDerivAt
        (fun t => Real.log
          (amplitudeU p (κ*p) (p*concentrationRate κ + (z t j).1)))
        (exponentU p (κ*p) •
          fderiv ℝ (fun t => (z t j).1) 0) 0 := by
    simpa only [exponentU] using hlogU
  have hlogV' :
      HasFDerivAt
        (fun t => Real.log
          (amplitudeV p (κ*p) (p*concentrationRate κ + (z t j).1)))
        (exponentV p (κ*p) •
          fderiv ℝ (fun t => (z t j).1) 0) 0 := by
    simpa only [exponentV] using hlogV
  have hprefU :
      BoundAt
        (fun t => amplitudeU p (κ*p)
          (p*concentrationRate κ + (z t j).1) / (κ*p))
        0 (K/p) :=
    absolute_prefactor_curve_bound
      (fun _ => Real.exp_pos _) hq0 hp0 hcU.le (hbU.trans hdiv)
      hB.le hF.le hM hell hdell hlogU' hvalueU
  have hprefV :
      BoundAt
        (fun t => amplitudeV p (κ*p)
          (p*concentrationRate κ + (z t j).1) / p)
        0 (K/p) :=
    absolute_prefactor_curve_bound
      (fun _ => Real.exp_pos _) hp0 hp0 hcV.le (hbV.trans hdiv)
      hB.le hF.le hM hell hdell hlogV' hvalueV
  have hm := hmass p κ 0 hpP₁ hκ n z hz hz₀ hdz j j
  have hscale : 2 * (K/p) * D = C/p := by
    dsimp [C]
    ring
  constructor
  · simpa only [hscale] using boundAt_mul hprefU hm.1
  · simpa only [hscale] using boundAt_mul hprefV hm.2.1

end RadialPower.Geometric
