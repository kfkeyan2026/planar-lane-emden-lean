import ProjectionFourthRemainderLifting
import ProjectionPhysicalFourthRemainder
import ProjectionExteriorCutoffJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace RadialPower.ProjectionCell
open ProjectionTail ProjectionSpatial

/-- The actual physical boundary remainders have global C4 liftings whose
true jets on any fixed bounded ambient set retain the literal smallness factor.
+The ambient set may contain boundary-chart compact sets crossing the frontier.
One threshold and constant precede all parameters, profiles, and centres. -/
theorem actual_physical_remainder_uniform_ambient_four_lifting {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {S : Set Plane} (hSb : Bornology.IsBounded S)
    {k₀ k₁ m l u d E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      2 < p ∧ 2 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s,
      ∀ ξ : Plane, Metric.ball ξ d ⊆ Ω →
      let F := fun x => exteriorCutoff ξ d hd x * physicalRemainderU a ell ξ x
      let G := fun x => exteriorCutoff ξ d hd x * physicalRemainderV a ell ξ x
      ContDiff ℝ 4 F ∧ ContDiff ℝ 4 G ∧
        EqOn F (physicalRemainderU a ell ξ) (frontier Ω) ∧
        EqOn G (physicalRemainderV a ell ξ) (frontier Ω) ∧
        ∀ x ∈ S, ∀ n : ℕ, n ≤ 4 →
          ‖iteratedFDeriv ℝ n F x‖ + ‖iteratedFDeriv ℝ n G x‖ ≤
            C * (Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨R,_hR,hradius⟩ := bounded_domain_uniform_radius (hΩb.union hSb)
  obtain ⟨K,hK,hcut⟩ := exterior_product_finite_jets 4 d hd R
  obtain ⟨P,D,hP,hD,hactual⟩ := actual_physical_remainder_four_jets
    (R := R) hJ hk₀ hk hm (div_pos hd (by norm_num : (0 : ℝ) < 4)) hE
  refine ⟨P,2*K*D,hP,by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp2,hq2,hstart,hjet⟩ := hactual p κ s ell hp hκ hs hell
  refine ⟨hp2,hq2,hstart,?_⟩
  intro a ξ hball
  have hξ : ξ ∈ Ω := hball (Metric.mem_ball_self hd)
  let A : ℝ := D * (Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  have hp0 : 0 < p := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hj (x : Plane) (hlo : d/4 ≤ ‖x-ξ‖) (hhi : ‖x-ξ‖ ≤ R)
      (n : ℕ) (hn : n ≤ 4) :
      ‖iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x‖ +
        ‖iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x‖ ≤ A :=
    (hjet a ξ x hlo hhi).2.2 n hn
  obtain ⟨hF,hFbound⟩ := hcut ξ (physicalRemainderU a ell ξ) A hA
    (fun x hx => (physical_remainders_contDiffAt_four a hp2 hq2 ell ξ x hx).1)
    (fun x hlo hhi n hn =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hj x hlo hhi n hn))
  obtain ⟨hG,hGbound⟩ := hcut ξ (physicalRemainderV a ell ξ) A hA
    (fun x hx => (physical_remainders_contDiffAt_four a hp2 hq2 ell ξ x hx).2)
    (fun x hlo hhi n hn =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hj x hlo hhi n hn))
  refine ⟨hF,hG,exterior_product_eq_on_boundary hΩ hd hball _,
    exterior_product_eq_on_boundary hΩ hd hball _,?_⟩
  intro x hx n hn
  calc
    _ ≤ K*A+K*A := add_le_add (hFbound x (hradius ξ (Or.inl hξ) x (subset_closure (Or.inr hx))) n hn)
      (hGbound x (hradius ξ (Or.inl hξ) x (subset_closure (Or.inr hx))) n hn)
    _ = _ := by dsimp [A]; ring

end RadialPower.ProjectionCell
