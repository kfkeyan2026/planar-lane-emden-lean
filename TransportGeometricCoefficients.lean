import MatchingCoefficientJets
import MatchingAmplitudeRatios

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set RadialShooting
open scoped Topology ContDiff

namespace RadialPower.Geometric

open Matching ProjectionCell Matching.C1Algebra

private theorem curve_comp_bound
    {f g : ℝ → ℝ} {D M : ℝ}
    (hf : BoundAt f (g 0) D)
    (hg : DifferentiableAt ℝ g 0)
    (hM : 0 ≤ M)
    (hd : ‖fderiv ℝ g 0‖ ≤ M) :
    BoundAt (fun s => f (g s)) 0 (D * (1 + M)) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hf.2.1
  have hh := hf.1.hasFDerivAt.comp 0 hg.hasFDerivAt
  refine ⟨hh.differentiableAt, ?_, ?_⟩
  · exact hf.2.1.trans (by nlinarith)
  · change ‖fderiv ℝ (f ∘ g) 0‖ ≤ D * (1 + M)
    rw [hh.fderiv]
    calc
      _ ≤ ‖fderiv ℝ f (g 0)‖ * ‖fderiv ℝ g 0‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ D * M :=
        mul_le_mul hf.2.2 hd (norm_nonneg _) hD
      _ ≤ D * (1 + M) := by nlinarith

private theorem curve_exp_bound
    {a b : ℝ → ℝ} {c B E M : ℝ}
    (ha : DifferentiableAt ℝ a 0)
    (hb : DifferentiableAt ℝ b 0)
    (ha₀ : |a 0| ≤ E) (hb₀ : |b 0| ≤ E)
    (ha' : ‖fderiv ℝ a 0‖ ≤ M)
    (hb' : ‖fderiv ℝ b 0‖ ≤ M)
    (hc : 0 ≤ c) (hcB : c ≤ B)
    (hB : 0 ≤ B) (_hE : 0 ≤ E) (hM : 0 ≤ M) :
    BoundAt (fun s => Real.exp (c * (b s - a s))) 0
      (Real.exp (2 * B * E) * (1 + 2 * B * M)) := by
  have hdiff : |b 0 - a 0| ≤ 2 * E :=
    (abs_sub _ _).trans (by linarith)
  have harg : c * (b 0 - a 0) ≤ 2 * B * E := by
    calc
      _ ≤ |c * (b 0 - a 0)| := le_abs_self _
      _ = c * |b 0 - a 0| := by rw [abs_mul, abs_of_nonneg hc]
      _ ≤ B * (2 * E) :=
        mul_le_mul hcB hdiff (abs_nonneg _) hB
      _ = _ := by ring
  have hexp :
      Real.exp (c * (b 0 - a 0)) ≤ Real.exp (2 * B * E) :=
    Real.exp_le_exp.mpr harg
  have hsub := hb.hasFDerivAt.sub ha.hasFDerivAt
  have hinner := hsub.const_mul c
  have hh := hinner.exp
  have hdsub :
      ‖fderiv ℝ b 0 - fderiv ℝ a 0‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans (by linarith)
  have hdinner :
      ‖c • (fderiv ℝ b 0 - fderiv ℝ a 0)‖ ≤ 2 * B * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    calc
      _ ≤ B * (2 * M) :=
        mul_le_mul hcB hdsub (norm_nonneg _) hB
      _ = _ := by ring
  have hnonneg : 0 ≤ 2 * B * M := by positivity
  refine ⟨hh.differentiableAt, ?_, ?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    exact hexp.trans (by
      nlinarith [Real.exp_pos (2 * B * E)])
  · change ‖fderiv ℝ (fun s => Real.exp (c * (b - a) s)) 0‖ ≤
      Real.exp (2 * B * E) * (1 + 2 * B * M)
    rw [hh.fderiv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (2 * B * E) * (2 * B * M) :=
        mul_le_mul hexp hdinner (norm_nonneg _)
          (Real.exp_pos _).le
      _ ≤ Real.exp (2 * B * E) * (1 + 2 * B * M) := by
        nlinarith [Real.exp_pos (2 * B * E)]

theorem uniform_actual_geometric_coefficient_curves
    {k₀ k₁ m l u E M : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hE : 0≤E) (hM : 0≤M) :
    ∃ P C : ℝ, 1<P ∧ 0<C ∧ ∀ p κ L : ℝ, P≤p → κ∈Icc k₀ k₁ →
    ∀ n : ℕ, ∀ z : ℝ → Fin n → ℝ×ℝ, DifferentiableAt ℝ z 0 →
    (∀ j, |(z 0 j).1|≤E ∧ |(z 0 j).2|≤E) → ‖deriv z 0‖≤M →
    ∀ i j : Fin n,
      BoundAt (fun s => (shiftedCoefficient p κ (z s j).2).1.1) 0 C ∧
      BoundAt (fun s => (shiftedCoefficient p κ (z s j).2).1.2) 0 C ∧
      BoundAt (fun s => (amplitudeU p (κ*p) (L+(z s j).1)/
        amplitudeU p (κ*p) (L+(z s i).1))*(shiftedCoefficient p κ (z s j).2).1.1) 0 C ∧
      BoundAt (fun s => (amplitudeV p (κ*p) (L+(z s j).1)/
        amplitudeV p (κ*p) (L+(z s i).1))*(shiftedCoefficient p κ (z s j).2).1.2) 0 C := by
  obtain ⟨P₁, D, _hP₁, hD, hjets⟩ :=
    Matching.ExpansionParameterInterval.uniform_shifted_coefficient_jets hJ hk₀ hk hE
  obtain ⟨P₂, B, _hP₂, hB, hexponents⟩ :=
    scaling_exponents_uniform hk₀ hk
  let A : ℝ := D * (1 + M)
  let R : ℝ := Real.exp (2 * B * E) * (1 + 2 * B * M)
  let C : ℝ := 1 + A + 2 * R * A
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A ≤ C := by
    dsimp [C]
    linarith [mul_pos hR hA]
  have hprodC : 2 * R * A ≤ C := by
    dsimp [C]
    linarith
  refine ⟨max 2 (max P₁ P₂), C, ?_, hC, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  intro p κ L hp hκ n z hz hz₀ hdz i j
  have hp₂ : 2 ≤ p := (le_max_left _ _).trans hp
  have hp₁ : 1 ≤ p := by linarith
  have hpP₁ : P₁ ≤ p :=
    (le_max_left P₁ P₂).trans ((le_max_right _ _).trans hp)
  have hpP₂ : P₂ ≤ p :=
    (le_max_right P₁ P₂).trans ((le_max_right _ _).trans hp)
  have hdzF : ‖fderiv ℝ z 0‖ ≤ M := by
    rw [← norm_deriv_eq_norm_fderiv]
    exact hdz
  let ell : Fin n → (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
    fun r => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.proj r)
  let tau : Fin n → (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
    fun r => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.proj r)
  have hellnorm : ∀ r, ‖ell r‖ ≤ 1 := by
    intro r
    apply (ell r).opNorm_le_bound (by norm_num)
    intro v
    change ‖(v r).1‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using
      (norm_fst_le (v r)).trans (norm_le_pi_norm v r)
  have htaunorm : ∀ r, ‖tau r‖ ≤ 1 := by
    intro r
    apply (tau r).opNorm_le_bound (by norm_num)
    intro v
    change ‖(v r).2‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using
      (norm_snd_le (v r)).trans (norm_le_pi_norm v r)
  have hcoord :
      ∀ Q : (Fin n → ℝ × ℝ) →L[ℝ] ℝ, ‖Q‖ ≤ 1 →
        DifferentiableAt ℝ (fun s => Q (z s)) 0 ∧
        ‖fderiv ℝ (fun s => Q (z s)) 0‖ ≤ M := by
    intro Q hQ
    have hh := Q.hasFDerivAt.comp 0 hz.hasFDerivAt
    refine ⟨hh.differentiableAt, ?_⟩
    change ‖fderiv ℝ (Q ∘ z) 0‖ ≤ M
    rw [hh.fderiv]
    calc
      _ ≤ ‖Q‖ * ‖fderiv ℝ z 0‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * M := mul_le_mul hQ hdzF (norm_nonneg _) (by norm_num)
      _ = M := one_mul _
  have heli := hcoord (ell i) (hellnorm i)
  have helj := hcoord (ell j) (hellnorm j)
  have htj := hcoord (tau j) (htaunorm j)
  let U : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let V : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hU : ‖U‖ ≤ 1 := by
    apply U.opNorm_le_bound (by norm_num)
    intro v
    change ‖v.1.1‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using
      (norm_fst_le v.1).trans (norm_fst_le v)
  have hV : ‖V‖ ≤ 1 := by
    apply V.opNorm_le_bound (by norm_num)
    intro v
    change ‖v.1.2‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using
      (norm_snd_le v.1).trans (norm_fst_le v)
  obtain ⟨_, _, _, hscalar⟩ :=
    hjets p κ (z 0 j).2 hpP₁ hκ (hz₀ j).2
  have hmU :
      BoundAt (fun s => (shiftedCoefficient p κ (z s j).2).1.1) 0 A := by
    exact curve_comp_bound (hscalar U hU).2.1 htj.1 hM htj.2
  have hmV :
      BoundAt (fun s => (shiftedCoefficient p κ (z s j).2).1.2) 0 A := by
    exact curve_comp_bound (hscalar V hV).2.1 htj.1 hM htj.2
  obtain ⟨hcU, hcV, hbU, hbV⟩ := hexponents p κ hpP₂ hκ
  have hdiv : B / p ≤ B := (div_le_self hB.le hp₁)
  have hrU :
      BoundAt
        (fun s => Real.exp
          (exponentU p (κ * p) * ((z s j).1 - (z s i).1))) 0 R :=
    curve_exp_bound heli.1 helj.1 (hz₀ i).1 (hz₀ j).1
      heli.2 helj.2 hcU.le (hbU.trans hdiv) hB.le hE hM
  have hrV :
      BoundAt
        (fun s => Real.exp
          (exponentV p (κ * p) * ((z s j).1 - (z s i).1))) 0 R :=
    curve_exp_bound heli.1 helj.1 (hz₀ i).1 (hz₀ j).1
      heli.2 helj.2 hcV.le (hbV.trans hdiv) hB.le hE hM
  refine ⟨hmU.mono hAC, hmV.mono hAC, ?_, ?_⟩
  · simpa only [(actual_amplitude_ratios p (κ * p) L _ _).1] using
      (boundAt_mul hrU hmU).mono hprodC
  · simpa only [(actual_amplitude_ratios p (κ * p) L _ _).2] using
      (boundAt_mul hrV hmV).mono hprodC

end RadialPower.Geometric
