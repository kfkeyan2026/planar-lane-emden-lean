import TubeModulationGramEquiv
import TubeModulationScaleRatio
import PaperRefinedCanonicalMatchingError

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open Matching MatchingGreen ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual matching, with constants before p and kappa, supplies both
cross-center scale comparability and the small relative scale variation.
Only genuine matching equations in the canonical tube are assumed. -/
theorem actual_matching_scale_ratios {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) :
    ∃P H M:ℝ,1<P ∧ 0<H ∧ 0<M ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→
      ∀z:(Fin N→E)→Fin N→ℝ×ℝ,∀S:Set (Fin N→E),Convex ℝ S→S⊆K→
      (∀ξ∈S,∀ᶠβ in 𝓝 ξ,
        ‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hg)
          (fun x q=>canonicalGreen hΩ hb hg (x,q)) β‖≤1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hg)
          (fun x q=>canonicalGreen hΩ hb hg (x,q)) β (z β)=0)→
      (∀ξ∈S,‖z ξ‖≤H ∧ ContDiffAt ℝ 1 z ξ ∧ ∀j,
        ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖≤M) ∧
      (∀ξ∈S,∀β∈S,∀i j:Fin N,
        Real.exp (-physicalMatchingL p κ z j β)/Real.exp (-physicalMatchingL p κ z i ξ)≤Real.exp (2*H)) ∧
      ∀ξ∈S,∀β∈S,∀j:Fin N,
        Real.exp (-(M*‖β-ξ‖))≤Real.exp (-physicalMatchingL p κ z j β)/Real.exp (-physicalMatchingL p κ z j ξ) ∧
        Real.exp (-physicalMatchingL p κ z j β)/Real.exp (-physicalMatchingL p κ z j ξ)≤Real.exp (M*‖β-ξ‖) ∧
        (M*‖β-ξ‖≤1→
          |Real.exp (-physicalMatchingL p κ z j β)/Real.exp (-physicalMatchingL p κ z j ξ)-1|≤
            Real.exp 1*M*‖β-ξ‖) := by
  obtain ⟨P₀,H,_M,V,hP₀,hH,_hM,hV,hjet⟩:=uniform_actual_matching_jet_bounds
    hΩ hb hg hJ hk₀ hk hK hsub
  obtain ⟨P₁,_C,hP₁,_hC,hreg⟩:=uniform_actual_matching_error_first_jet hΩ hb hg hk₀ hk hK hsub
  refine ⟨max P₀ P₁,H,V,hP₀.trans_le (le_max_left _ _),hH,hV,?_⟩
  intro p κ hpP hκ z S hS hSK hnear
  have hbound (ξ) (hξ:ξ∈S) : ‖z ξ‖≤H ∧ ContDiffAt ℝ 1 z ξ ∧ ∀j,
      ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖≤V := by
    have hj:=hjet p κ ((le_max_left _ _).trans hpP) hκ z ξ (hSK hξ) (hnear ξ hξ)
    refine ⟨hj.1,(hreg p κ ((le_max_right _ _).trans hpP) hκ z ξ (hSK hξ) (hnear ξ hξ)).1,?_⟩
    intro j
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg p) (norm_nonneg _))).trans (hj.2.2 j).2
  refine ⟨hbound,?_,?_⟩
  · intro ξ hξ β hβ i j
    have hi:= (norm_fst_le (z ξ i)).trans ((norm_le_pi_norm (z ξ) i).trans (hbound ξ hξ).1)
    have hj:= (norm_fst_le (z β j)).trans ((norm_le_pi_norm (z β) j).trans (hbound β hβ).1)
    rw [←Real.exp_sub]
    apply Real.exp_le_exp.mpr
    dsimp only [physicalMatchingL]
    rw [Real.norm_eq_abs] at hi hj
    linarith [(abs_le.mp hi).2,(abs_le.mp hj).1]
  · intro ξ hξ β hβ j
    have hL : ∀x∈S,DifferentiableAt ℝ (physicalMatchingL p κ z j) x := by
      intro x hx
      exact (contDiffAt_const.add ((contDiffAt_pi.mp (hbound x hx).2.1) j).fst).differentiableAt
        (by norm_num)
    have hDL : ∀x∈S,‖fderiv ℝ (physicalMatchingL p κ z j) x‖≤V:=fun x hx=>(hbound x hx).2.2 j
    have hr:=exponential_scale_ratio_of_fderiv_bound hS _ hL hV.le hDL hξ hβ 0
    simp only [zero_add] at hr
    refine ⟨hr.1,hr.2,?_⟩
    intro hs
    simpa only [zero_add] using exponential_scale_ratio_sub_one_of_fderiv_bound hS _ hL hV.le hDL hξ hβ 0 hs

end PlanarArxiv.Construction
