import PaperIdentificationPerturbedInverse
import MatchingResidualVector

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Metric
open scoped ContDiff
namespace PlanarArxiv.Multicore
open RadialPower RadialPower.Matching
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Uniform quantitative injectivity of the literal construction
matching map on any fixed bounded state set. Both states remain free;
in particular one can be the actual state obtained by blow-up and the
other the already selected construction matching branch. -/
theorem original_matching_system_inverse {n:ℕ} {k₀ k₁ m l u S:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁) (hS:1≤S)
    {R:Plane→ℝ} {G:Plane→Plane→ℝ} {K:Set (Fin n→Plane)}
    (hK:IsCompact K) (hR:∀ξ∈K,∀i,ContDiffAt ℝ 1 R (ξ i))
    (hG:∀ξ∈K,∀i j,i≠j → ContDiffAt ℝ 1 (fun y:Plane×Plane=>G y.1 y.2) (ξ i,ξ j)) :
    ∃P>0,∃C>0,∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀ξ∈K,
      ∀z w:Fin n→ℝ×ℝ,‖z‖≤S→‖w‖≤S→
        ‖z-w‖≤C*‖matchingSystem p κ R G ξ z-matchingSystem p κ R G ξ w‖ := by
  obtain ⟨L,hL,hblock⟩:=actual_radial_block_inverse_norm_uniform hk₀ hk
  obtain ⟨P,A,hP,hA,hres⟩:=ExpansionParameterInterval.uniform_matching_residual_C1 hJ hk₀ hk hS hK hR hG
  refine ⟨max P (2*L*A),hP.trans_le (le_max_left _ _),2*L,by positivity,?_⟩
  intro p κ hp hκ ξ hξ z w hz hw
  have hpP:P≤p:=(le_max_left _ _).trans hp
  have hp0:0<p:=hP.trans_le hpP
  have hpa:2*L*A≤p:=(le_max_right _ _).trans hp
  have hsmall:L*(A/p)≤1/2:=by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hp0).mpr
    nlinarith only [hpa]
  let E:(Fin n→Plane)×(Fin n→ℝ×ℝ)→(Fin n→ℝ×ℝ):=
    fun y=>matchingResidual p κ R G y.1 y.2
  let T:Set ((Fin n→Plane)×(Fin n→ℝ×ℝ)):={ξ}×ˢclosedBall 0 S
  have hconv:Convex ℝ T:=(convex_singleton ξ).prod (convex_closedBall 0 S)
  have hd (y:(Fin n→Plane)×(Fin n→ℝ×ℝ)) (hy:y∈T):
      DifferentiableAt ℝ E y ∧ ‖fderiv ℝ E y‖≤A/p:=by
    rcases y with ⟨x,t⟩
    have he:x=ξ:=hy.1
    subst x
    have ht:‖t‖≤S:=by simpa only [mem_closedBall,dist_zero_right] using hy.2
    have hh:=hres p κ hpP hκ ξ hξ t ht
    exact ⟨hh.1.differentiableAt (by norm_num),hh.2.2⟩
  have hzT:(ξ,z)∈T:=⟨rfl,by simpa only [mem_closedBall,dist_zero_right] using hz⟩
  have hwT:(ξ,w)∈T:=⟨rfl,by simpa only [mem_closedBall,dist_zero_right] using hw⟩
  have hLip:‖matchingResidual p κ R G ξ z-matchingResidual p κ R G ξ w‖≤(A/p)*‖z-w‖:=by
    have hh:=hconv.norm_image_sub_le_of_norm_fderiv_le (fun y hy=>(hd y hy).1)
      (fun y hy=>(hd y hy).2) hwT hzT
    simpa only [E,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg (z-w))] using hh
  have hlin (t:Fin n→ℝ×ℝ):
      -(radialBlockFamily n (hk₀.trans_le hκ.1)) (t-leadingConfiguration κ R G ξ)+
        matchingResidual p κ R G ξ t=matchingSystem p κ R G ξ t:=by
    rw [matchingResidual,leadingMatchingSystem_eq_block (hk₀.trans_le hκ.1)]
    abel
  have hh:=perturbed_linear_distance_of_remainder_bound
    (radialBlockFamily n (hk₀.trans_le hκ.1)) (matchingResidual p κ R G ξ)
    (leadingConfiguration κ R G ξ) hL.le ((hblock κ hκ).2 n) hsmall hLip
  simpa only [hlin] using hh

end PlanarArxiv.Multicore
