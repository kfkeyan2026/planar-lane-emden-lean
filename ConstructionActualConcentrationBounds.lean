import ConstructionCenterAmplitude
import NonlinearCorrectedExteriorData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology BoundedContinuousFunction

namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The first actual corrected component has a positive common lower bound
at every moving center, derived from its amplitude and the center error. -/
theorem actual_family_center_U_lower {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg η M Cc : ℝ} {χ : ℝ → ℝ}
    {K : Set (Fin N → E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    (hη : 0 < η) (hM : 0 < M)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω) :
    ∃ P : ℝ, 0 < P ∧ ∀ p : ℝ, P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
        (1 / 2 : ℝ) ≤ a.correctedU t ((a.d t).ξ i) := by
  obtain ⟨P₀, C, hP₀, _hC, hrate⟩ := actual_family_center_amplitude_rate
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hη hM hinside
  obtain ⟨P₁, _hP₁, hamp⟩ := actual_amplitudes_uniform_limit
    hk₀ hk hH (1 / 4) (by norm_num)
  refine ⟨max P₀ (max P₁ (4*C)), hP₀.trans_le (le_max_left _ _), ?_⟩
  intro p hp a t i
  have hp₀ : P₀ ≤ p := (le_max_left _ _).trans hp
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpC : 4*C ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hp0 : 0 < p := hP₀.trans_le hp₀
  let d := a.d t
  have hdp : d.p = p := a.hdp t
  have hκ : 0 < d.κ := hk₀.trans_le d.hκ.1
  have hrat := hrate p hp₀ a t i
  have ha := (hamp d.p d.κ (d.z i).1 (by simpa only [hdp] using hp₁)
    d.hκ (d.hz i).1).2.2
  have he : 1 ≤ Real.exp (1/(1+d.κ)) :=
    Real.one_le_exp (by positivity)
  have hCp : C / p ≤ (1/4 : ℝ) := (div_le_iff₀ hp0).mpr (by linarith)
  let A := amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)
  let B := amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)
  change |a.correctedU t (d.ξ i)-A| + |a.correctedV t (d.ξ i)-B| ≤ C/p at hrat
  change |A-Real.exp (1/(1+d.κ))| + |B-Real.exp (d.κ/(1+d.κ))| ≤ 1/4 at ha
  have hA : (3/4 : ℝ) ≤ A := by
    linarith [neg_abs_le (A-Real.exp (1/(1+d.κ))),
      abs_nonneg (B-Real.exp (d.κ/(1+d.κ)))]
  change (1/2 : ℝ) ≤ a.correctedU t (d.ξ i)
  linarith [neg_abs_le (a.correctedU t (d.ξ i)-A),
    abs_nonneg (a.correctedV t (d.ξ i)-B)]

/-- A scalar exterior decay bound for the actual family; all source and
multiplier terms are eliminated inside the proof. -/
theorem actual_family_exterior_U_bound {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg η M Cc r : ℝ} {χ : ℝ → ℝ}
    {K : Set (Fin N → E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hρ : 0 < ρ) (hH : 0 ≤ H) (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hη : 0 < η) (hM : 0 < M) (hr : 0 < r) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p : ℝ, P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K, ∀ x ∈ closure Ω,
      (∀ i, r ≤ ‖x-(a.d t).ξ i‖) → |a.correctedU t x| ≤ C/p := by
  obtain ⟨P, C, hP, hC, hbound⟩ := actual_corrected_exterior_value_source_bound
    (Cg := Cg) (Cr := Cg) (σ := 0) (Cc := 0) (χ := fun _ => 0)
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hK hinside
    (by norm_num) (by norm_num) hη (by simp) hM (by norm_num) hr
  refine ⟨P, C, hP, hC, ?_⟩
  intro p hp a t x hx hfar
  have hd := a.hdp t
  have hh := hbound (a.d t) (by simpa only [hd] using hp)
    (a.z t) (fun _ => 0) (a.small t) (by simp) x hx hfar
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at hh
  have hn := abs_nonneg ((a.d t).sumV x+closedDatumExtension (a.z t).2 x)
  have hnu := abs_nonneg ((max ((a.d t).sumU x+closedDatumExtension (a.z t).1 x) 0)^
    ((a.d t).κ*(a.d t).p))
  have hnv := abs_nonneg ((max ((a.d t).sumV x+closedDatumExtension (a.z t).2 x) 0)^
    (a.d t).p)
  rw [hd] at hh hnu hnv
  change |(a.d t).sumU x+closedDatumExtension (a.z t).1 x| ≤ C/p
  linarith

end RadialPower.ReducedEquations
