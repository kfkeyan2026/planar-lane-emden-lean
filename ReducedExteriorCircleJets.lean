import ReducedExteriorGradientJointC1
import ReducedMovingGradientC1
import ReducedGradientRieszDerivative
import CorrectionCircleNeighborhood

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ReducedC1
open ReducedEquations TransportCorrection
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Original integration circles lie in the strict exterior region where
the actual gradient family is jointly C1. This supplies the actual full
configuration derivatives and their continuity under the circle integral. -/
theorem exterior_circle_gradient_parameter_jets
    {N : ℕ} {U : Set (Fin N → Plane)} {Ω : Set Plane}
    (hU : IsOpen U) (hΩ : IsOpen Ω) {ρ r₀ R α A : ℝ}
    (hρ : 0<ρ) (hA : 0≤A) (hα : 0<α)
    (hR : 3*ρ<R) (hr₀ : r₀<3*ρ)
    (hinside : ∀ ξ∈U, ∀ i, ball (ξ i) R⊆Ω)
    (hsep : ∀ ξ∈U, ∀ i j, i≠j → Disjoint (ball (ξ i) R) (ball (ξ j) R))
    (u v : (Fin N → Plane) → Plane → ℝ)
    (GU GV : (Fin N → Plane) → closure Ω →ᵇ (Plane →L[ℝ] ℝ))
    (hGU : ContDiffOn ℝ 1 GU U) (hGV : ContDiffOn ℝ 1 GV U)
    (heU : ∀ t∈U, ∀ x:Plane, ∀ hx:x∈Ω, GU t ⟨x,subset_closure hx⟩=fderiv ℝ (u t) x)
    (heV : ∀ t∈U, ∀ x:Plane, ∀ hx:x∈Ω, GV t ⟨x,subset_closure hx⟩=fderiv ℝ (v t) x)
    (hjets : ∀ t∈U, NonlinearFixedPoint.ActualExteriorC2Bound Ω t r₀ α (u t) (v t) A)
    (i : Fin N) :
    let F : (Fin N → Plane)×ℝ → Plane×Plane := fun z =>
      (DeGiorgi.smoothGradField (u z.1) (z.1 i+(3*ρ) • circleNormal z.2),
       DeGiorgi.smoothGradField (v z.1) (z.1 i+(3*ρ) • circleNormal z.2))
    ContDiffOn ℝ 1 F (U×ˢ(univ:Set ℝ)) ∧
      ContinuousOn (movingParameterDerivative F) (U×ˢ(univ:Set ℝ)) ∧
      ∀ ξ∈U, ∀ θ:ℝ,
        HasFDerivAt (fun β => F (β,θ)) (movingParameterDerivative F (ξ,θ)) ξ := by
  intro F
  have hfull := exterior_gradients_joint_contDiffAt hU hΩ hA hα
    (fun ξ:Fin N → Plane => ξ) continuousOn_id u v GU GV hGU hGV heU heV hjets
  let J : (Fin N → Plane)×ℝ → (Fin N → Plane)×Plane :=
    fun z => (z.1,z.1 i+(3*ρ) • circleNormal z.2)
  have hJ : ContDiff ℝ 1 J :=
    contDiff_fst.prodMk (((contDiff_apply ℝ Plane i).comp contDiff_fst).add
      ((circleNormal_contDiff.comp contDiff_snd).const_smul (3*ρ)))
  have hFat : ∀ z∈U×ˢ(univ:Set ℝ), ContDiffAt ℝ 1 F z := by
    rintro ⟨ξ,θ⟩ ⟨hξ,_⟩
    let x := ξ i+(3*ρ) • circleNormal θ
    have hdist : ‖x-ξ i‖=3*ρ := by
      simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,circleNormal_norm,
        mul_one,abs_of_pos (by positivity : 0<3*ρ)]
    have hxball : x∈ball (ξ i) R := by simpa only [mem_ball,dist_eq_norm,hdist] using hR
    have hfar (j : Fin N) : r₀<‖x-ξ j‖ := by
      by_cases hij : i=j
      · simpa only [←hij,hdist] using hr₀
      · have hn : x∉ball (ξ j) R := fun hxj =>
          Set.disjoint_left.mp (hsep ξ hξ i j hij) hxball hxj
        have hh : R≤‖x-ξ j‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using hn
        exact (hr₀.trans hR).trans_le hh
    obtain ⟨hu,hv⟩ := hfull (ξ,x) hξ (hinside ξ hξ i hxball) hfar
    have h1 := (InnerProductSpace.toDual ℝ Plane).symm.contDiff.contDiffAt.comp
      (ξ,θ) (hu.comp (ξ,θ) hJ.contDiffAt)
    have h2 := (InnerProductSpace.toDual ℝ Plane).symm.contDiff.contDiffAt.comp
      (ξ,θ) (hv.comp (ξ,θ) hJ.contDiffAt)
    convert h1.prodMk h2 using 1
    funext z
    simp only [F,smoothGradField_eq_gradient]
    rfl
  refine ⟨fun z hz => (hFat z hz).contDiffWithinAt,?_,?_⟩
  · intro z hz
    exact ((hFat z hz).continuousAt_fderiv (by norm_num)).clm_comp
      continuousAt_const |>.continuousWithinAt
  · intro ξ hξ θ
    have hline : HasFDerivAt (fun β:Fin N → Plane => (β,θ))
        (ContinuousLinearMap.inl ℝ (Fin N → Plane) ℝ) ξ := by
      simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
        ((ContinuousLinearMap.inl ℝ (Fin N → Plane) ℝ).hasFDerivAt (x:=ξ)).add_const
          ((0:Fin N → Plane),θ)
    exact ((hFat (ξ,θ) ⟨hξ,mem_univ _⟩).differentiableAt (by norm_num)).hasFDerivAt.comp ξ hline

end RadialPower.ReducedC1
