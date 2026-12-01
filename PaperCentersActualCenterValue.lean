import PaperActualReducedFamilyData
import PaperGeometricActualErrors
import ResidualAmplitudeLower
import NonlinearExponentialSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- At a genuine matched center the geometric error vanishes exactly and
the actual radial v profile is normalized to zero. -/
theorem actual_background_center_V {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m : ℝ} {K : Set (Fin N → E)}
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (i : Fin N) :
    d.sumV (d.ξ i) = amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)+
      localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i (d.ξ i) := by
  have hh := (actual_matched_sum_identity hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hmatch i (d.ξ i)).2
  change d.sumV (d.ξ i) = _ at hh
  have hz := (actual_errors_center hΩ hb hgraph d.p d.κ d.ξ d.z i).2
  have hv : matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i (d.ξ i) =
      amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1) := by
    simp only [matchedCellV,sub_self,norm_zero,mul_zero,
      (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).initial_v,add_zero]
    exact div_mul_cancel₀ _ (by linarith [d.hp])
  simpa only [hz,mul_zero,add_zero,hv] using hh

/-- A common threshold makes the actual corrected v strictly positive at
every bubble center. The amplitude lower bound, geometric error and
nonlinear correction are supplied by the constructed family itself. -/
theorem actual_family_center_V_positive {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hCg : 0 ≤ Cg) (hm : 2 < m) (hη : 0 < η) (hM : 0 < M)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω) :
    ∃ P b : ℝ, 0 < P ∧ 0 < b ∧ ∀ p : ℝ, P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
        b ≤ a.correctedV t ((a.d t).ξ i) := by
  let b₀ : ℝ := Real.exp (-(2*H+2/k₀+2*k₁+1))
  have hb₀ : 0 < b₀ := Real.exp_pos _
  obtain ⟨Pc,hPc,hsmall⟩ := actual_concentration_contraction_threshold
    (D := 0) (C₀ := 1) hk₀ hk hη hM le_rfl zero_lt_one
  let P := max Pc (max 2 (max (2/k₀) (2*(Cg+1)/b₀)))
  refine ⟨P,b₀/2,hPc.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p hp a t i
  let d := a.d t
  have hd : d.p = p := a.hdp t
  have hp2 : 2 ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp0 : 0 < p := by linarith
  have hpq : 2/k₀ ≤ p := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpbound : 2*(Cg+1)/b₀ ≤ p := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hq2 : 2 ≤ d.κ*d.p := by
    rw [hd]
    have hh := (div_le_iff₀ hk₀).mp hpq
    have hh' := mul_le_mul_of_nonneg_right d.hκ.1 hp0.le
    nlinarith
  have hkpos : 0 < d.κ := hk₀.trans_le d.hκ.1
  have hlam : 0 ≤ concentrationRate d.κ := by unfold concentrationRate; positivity
  have hB : b₀ ≤ amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1) :=
    ((uniform_compact_amplitude_lower k₀ k₁ H hk₀ hk hH).2 d.p d.κ
      (concentrationRate d.κ) (d.z i).1 (by simpa only [hd] using hp2)
      hq2 d.hκ hlam (d.hz i).1).2
  have hε1 : Real.exp (-(d.p*concentrationRate d.κ)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg (by linarith [d.hp]) hlam)
  have hrpow : (Real.exp (-(d.p*concentrationRate d.κ)))^(m-2) ≤ 1 :=
    Real.rpow_le_one (Real.exp_pos _).le hε1 (by linarith)
  have hrem := d.hrem i (d.ξ i) (mem_ball_self (by positivity))
  have hremV : |localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i (d.ξ i)| ≤ Cg/p := by
    have hbnd : Cg*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p ≤ Cg/p := by
      have hmulp : Cg*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2) ≤ Cg := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow hCg
      rw [hd]
      exact div_le_div_of_nonneg_right (by simpa only [hd] using hmulp) hp0.le
    have hh : |localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i (d.ξ i)| ≤
        Cg*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p := by
      linarith only [hrem,abs_nonneg
        (localRemainderU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i (d.ξ i))]
    exact hh.trans hbnd
  have hx : d.ξ i ∈ closure Ω := subset_closure
    (hinside d.ξ d.hξ i (mem_ball_self (by positivity)))
  have hcpoint : |closedDatumExtension (a.z t).2 (d.ξ i)| ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
    have hh := (a.z t).2.norm_coe_le_norm ⟨d.ξ i,hx⟩
    have hh' : |closedDatumExtension (a.z t).2 (d.ξ i)| ≤ ‖(a.z t).2‖ := by
      simpa only [closedDatumExtension_apply _ _ hx,Real.norm_eq_abs] using hh
    exact hh'.trans ((norm_snd_le (a.z t)).trans (a.small t))
  have hcsmall : |closedDatumExtension (a.z t).2 (d.ξ i)| ≤ 1/p := by
    apply hcpoint.trans
    simpa only [hd] using (hsmall p d.κ ((le_max_left _ _).trans hp) d.hκ).2.1
  have ht : (Cg+1)/p ≤ b₀/2 := by
    apply (div_le_iff₀ hp0).mpr
    have hh := (div_le_iff₀ hb₀).mp hpbound
    nlinarith
  change b₀/2 ≤ d.sumV (d.ξ i)+closedDatumExtension (a.z t).2 (d.ξ i)
  rw [actual_background_center_V]
  have hrlo := (abs_le.mp hremV).1
  have hclo := (abs_le.mp hcsmall).1
  have heq : Cg/p+1/p=(Cg+1)/p := by ring
  linarith

end PlanarArxiv.Construction
