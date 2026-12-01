import GeometricCoefficientBounds
import GeometricMatchedIdentity
import ProjectionAmplitudeUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
namespace RadialPower.Residual
open Matching ProjectionCell Geometric

/-- The actual Green coefficients of both matched projected cells are
uniformly O(1/p), from the genuine amplitude and finite radial mass bounds. -/
theorem uniform_matched_outer_coefficients {k₀ k₁ m l u E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      1 < p ∧ 1 < κ*p ∧ ∀ hp : 1<p, ∀ hq : 1<κ*p, ∀ ell t : ℝ,
      |ell| ≤ E → |t| ≤ E →
      |2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+ell)*
        massA (matchedProfile p κ t hp hq)/(κ*p)| +
      |2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+ell)*
        massB (matchedProfile p κ t hp hq)/p| ≤ C/p := by
  obtain ⟨P₁,D,W,hP₁,hD,_,hcoef⟩ := uniform_geometric_coefficients hJ hk₀ hk hE
  obtain ⟨P₂,A,B,hP₂,_,hB,hamp⟩ :=
    actual_amplitudes_uniform_prefactors hk₀ hk (show (0:ℝ)≤1 by norm_num) hE
  refine ⟨max P₁ P₂,4*Real.pi*B*D,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hp hκ
  have hp₁ : P₁≤p := (le_max_left _ _).trans hp
  have hp₂ : P₂≤p := (le_max_right _ _).trans hp
  obtain ⟨hpp,hqp,hb,_⟩ := hcoef p κ hp₁ hκ
  refine ⟨hpp,hqp,?_⟩
  intro hpq hqq ell t hell ht
  have hp0 : 0<p := by linarith
  have hq0 : 0<κ*p := by linarith
  have hk0 : 0<κ := hk₀.trans_le hκ.1
  have hlam : concentrationRate κ≤1 := by
    dsimp [concentrationRate]
    apply (div_le_iff₀ (by positivity : 0<2*(1+κ))).mpr
    linarith
  obtain ⟨_,_,ha0,hb0,_,_,hau,hbv⟩ := hamp p κ (concentrationRate κ) ell hp₂ hκ hlam hell
  have hmasses := hb t ht
  rw [shiftedCoefficient_eq_actual p κ t hpq hqq] at hmasses
  change |massA (matchedProfile p κ t hpq hqq)|≤D ∧
    |massB (matchedProfile p κ t hpq hqq)|≤D at hmasses
  have helper (a b q : ℝ) (ha : 0<a) (hq : 0<q) (hab : a/q≤B/p) (hb : |b|≤D) :
      |2*Real.pi*a*b/q| ≤ (2*Real.pi*B*D)/p := by
    have he : 2*Real.pi*a*b/q=(2*Real.pi)*(a/q)*b := by ring
    rw [he,abs_mul,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi),
      abs_of_pos (div_pos ha hq)]
    calc
      _ ≤ (2*Real.pi)*(B/p)*D :=
        mul_le_mul (mul_le_mul_of_nonneg_left hab (by positivity)) hb
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hu := helper _ _ _ ha0 hq0 hau hmasses.1
  have hv := helper _ _ _ hb0 hp0 hbv hmasses.2
  calc
    _ ≤ (2*Real.pi*B*D)/p+(2*Real.pi*B*D)/p := add_le_add hu hv
    _ = _ := by ring

/-- The real physical exponential remainder factor is at most one for
positive p and κ and nonnegative decay exponent. -/
theorem concentration_error_factor_le_one {p κ s : ℝ}
    (hp : 0 < p) (hk : 0 < κ) (hs : 0 ≤ s) :
    (Real.exp (-(p*concentrationRate κ)))^s ≤ 1 := by
  have hl : 0≤concentrationRate κ := by dsimp [concentrationRate]; positivity
  have he : Real.exp (-(p*concentrationRate κ))≤1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  exact Real.rpow_le_one (Real.exp_pos _).le he hs

end RadialPower.Residual
