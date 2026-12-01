import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualGramUniform
import PaperReducedActualForceMultiplier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual vector force paired with a coordinate is exactly the
transpose of the actual normalized Gram matrix on the same multipliers. -/
theorem actual_force_normalized_coordinate {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ : ℝ → ℝ} {η C : ℝ} (hρ : 0 < ρ) (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1) (hcut : ∀ s,2*ρ ≤ s → χ s=0)
    (hinside : ∀ i,ball (d.ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ i j,i≠j → Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)))
    (a : ActualNonlinearCorrection d χ η C) (i : Fin N) (j : Fin 2) :
    (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*
      (nonlinearForce d.p (d.κ*d.p) (fun x => d.sumU x+a.φ x)
        (fun x => d.sumV x+a.ψ x) (d.ξ i) (3*ρ)) j=
      -(∑l:Fin 2,a.c (i,l)*actualNonlinearTranslationGram d χ a i l j) := by
  let u := fun x => d.sumU x+a.φ x
  let v := fun x => d.sumV x+a.ψ x
  have hsub : closedBall (d.ξ i) (3*ρ)⊆Ω :=
    (closedBall_subset_ball (by linarith : 3*ρ < 4*ρ)).trans (hinside i)
  have hu x (hx : x∈closedBall (d.ξ i) (3*ρ)) : ContDiffAt ℝ 1 u x :=
    ((a.correctedU_C1.mono subset_closure) x (hsub hx)).contDiffAt (hΩ.mem_nhds (hsub hx))
  have hv x (hx : x∈closedBall (d.ξ i) (3*ρ)) : ContDiffAt ℝ 1 v x :=
    ((a.correctedV_C1.mono subset_closure) x (hsub hx)).contDiffAt (hΩ.mem_nhds (hsub hx))
  have hDu : ContinuousOn (DeGiorgi.smoothGradField u) (closedBall (d.ξ i) (3*ρ)) :=
    fun x hx => (smoothGradField_continuousAt_of_contDiffAt (hu x hx)).continuousWithinAt
  have hDv : ContinuousOn (DeGiorgi.smoothGradField v) (closedBall (d.ξ i) (3*ρ)) :=
    fun x hx => (smoothGradField_continuousAt_of_contDiffAt (hv x hx)).continuousWithinAt
  let J := fun l:Fin 2 => ∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x •
    (DeGiorgi.smoothGradField u x+DeGiorgi.smoothGradField v x)
  have hscalar (l:Fin 2) : actualNonlinearTranslationGram d χ a i l j=
      (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*(J l) j := by
    have hQ : Continuous (d.testingWeight χ (i,l)) := translationTestingWeight_continuous hχ.continuous _ _ _
    have hi : IntegrableOn (fun x => d.testingWeight χ (i,l) x •
        (DeGiorgi.smoothGradField u x+DeGiorgi.smoothGradField v x)) (ball (d.ξ i) (3*ρ)) :=
      ((hQ.continuousOn.smul (hDu.add hDv)).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have he := (EuclideanSpace.proj j : E →L[ℝ] ℝ).integral_comp_comm hi
    change (∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*
      (coordinatePartial u j x+coordinatePartial v j x))=(J l) j at he
    unfold actualNonlinearTranslationGram
    rw [←he]
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [coordinatePartial_add ((hu x (ball_subset_closedBall hx)).differentiableAt (by norm_num))
      ((hv x (ball_subset_closedBall hx)).differentiableAt (by norm_num))]
  rw [actual_nonlinear_force_multiplier hρ hχ hnear hcut hinside hsep a i]
  change (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*
    (-(∑l:Fin 2,a.c (i,l) • J l)) j= _
  simp only [Fin.sum_univ_two,PiLp.neg_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hscalar]
  ring

end PlanarArxiv.Construction
