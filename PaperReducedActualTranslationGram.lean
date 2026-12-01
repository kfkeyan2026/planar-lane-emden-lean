import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import ReducedPhysicalSingleGram
import PaperReducedActualProjectionGramDecay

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
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric Residual
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem coordinatePartial_add {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    coordinatePartial (fun y => f y+g y) i x=coordinatePartial f i x+coordinatePartial g i x := by
  unfold coordinatePartial
  erw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem testing_derivative_integrableOn {ξ : E} {R : ℝ} {Q f : E → ℝ}
    (hQ : Continuous Q) (hf : ∀ x∈closedBall ξ R,ContDiffAt ℝ 1 f x) (i : Fin 2) :
    IntegrableOn (fun x => Q x*coordinatePartial f i x) (ball ξ R) :=
  (hQ.continuousOn.mul (coordinatePartial_continuousOn hf i)).integrableOn_compact
    (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall

theorem testing_derivative_add {ξ : E} {R : ℝ} {Q f g : E → ℝ}
    (hQ : Continuous Q) (hf : ∀ x∈closedBall ξ R,ContDiffAt ℝ 1 f x)
    (hg : ∀ x∈closedBall ξ R,ContDiffAt ℝ 1 g x) (i : Fin 2) :
    (∫ x in ball ξ R,Q x*coordinatePartial (fun y => f y+g y) i x)=
      (∫ x in ball ξ R,Q x*coordinatePartial f i x)+(∫ x in ball ξ R,Q x*coordinatePartial g i x) := by
  rw [←integral_add (testing_derivative_integrableOn hQ hf i) (testing_derivative_integrableOn hQ hg i)]
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  dsimp only
  rw [coordinatePartial_add ((hf x (ball_subset_closedBall hx)).differentiableAt (by norm_num))
    ((hg x (ball_subset_closedBall hx)).differentiableAt (by norm_num)),mul_add]

variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N → E)}

def actualNonlinearTranslationGram
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ → ℝ) {η C : ℝ} (a : ActualNonlinearCorrection d χ η C)
    (i : Fin N) (l j : Fin 2) : ℝ :=
  (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*
    ∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*
      coordinatePartial (fun y => (d.sumU y+a.φ y)+(d.sumV y+a.ψ y)) j x

/-- Exact decomposition of the actual nonlinear translation matrix into
the same finite radial Gram entry and the two genuine error integrals. -/
theorem actual_nonlinear_translation_gram_decomposition
    {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    (hρ : 0 < ρ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hcut : ∀ s,2*ρ ≤ s → χ s=0) (hinside : ∀ i,ball (d.ξ i) (4*ρ)⊆Ω)
    {η C : ℝ} (a : ActualNonlinearCorrection d χ η C) (i : Fin N) (l j : Fin 2) :
    actualNonlinearTranslationGram d χ a i l j=
      actualSingleCutoffGramEntry d.p d.κ (d.z i).2 (d.z i).1
        (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq) χ l j+
      (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*
        (∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*
          coordinatePartial (actualPairProjectionError d i) j x)+
      (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*
        (∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*
          coordinatePartial (fun y => a.φ y+a.ψ y) j x) := by
  have hp : 0 < d.p := by linarith [d.hp]
  have hκ : 0 < d.κ := by
    by_contra hh
    have hh' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) hp.le
    linarith [d.hq]
  have hsub : closedBall (d.ξ i) (3*ρ)⊆Ω :=
    (closedBall_subset_ball (by linarith : 3*ρ < 4*ρ)).trans (hinside i)
  let cell := fun x => matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x+matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x
  have hcell : ContDiff ℝ 1 cell := ((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).1.add
    (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).2).of_le (by norm_num)
  have herror x (hx : x∈closedBall (d.ξ i) (3*ρ)) : ContDiffAt ℝ 1 (actualPairProjectionError d i) x :=
    (((actualPairProjectionError_contDiffOn d i).of_le (by norm_num)) x (hsub hx)).contDiffAt (hΩ.mem_nhds (hsub hx))
  have hcorr x (hx : x∈closedBall (d.ξ i) (3*ρ)) : ContDiffAt ℝ 1 (fun y => a.φ y+a.ψ y) x :=
    (((a.hφ.add a.hψ).mono subset_closure) x (hsub hx)).contDiffAt (hΩ.mem_nhds (hsub hx))
  have hQ : Continuous (d.testingWeight χ (i,l)) := translationTestingWeight_continuous hχ _ _ _
  have he : (fun y => (d.sumU y+a.φ y)+(d.sumV y+a.ψ y))=
      fun y => (cell y+actualPairProjectionError d i y)+(a.φ y+a.ψ y) := by
    funext y
    dsimp only [cell,actualPairProjectionError]
    ring
  unfold actualNonlinearTranslationGram
  rw [he,testing_derivative_add hQ (fun x hx => hcell.contDiffAt.add (herror x hx)) hcorr,
    testing_derivative_add hQ (fun _ _ => hcell.contDiffAt) herror,mul_add,mul_add]
  congr 2
  rw [←integral_const_mul]
  calc
    _ = ∫ x in ball (d.ξ i) (3*ρ),physicalSingleTranslationIntegrand
        (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq) χ
        (d.p*concentrationRate d.κ+(d.z i).1) (d.ξ i) l j x := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x _
      dsimp only [cell]
      rw [coordinatePartial_add
        ((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).1.differentiable (by norm_num) x)
        ((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).2.differentiable (by norm_num) x)]
      dsimp only [physicalSingleTranslationIntegrand,ActualLinearBackground.testingWeight,coordinatePartial]
      have hc := matched_physical_cells_identity d.p d.κ d.hp d.hq d.ξ d.z i
      rw [hc.1,hc.2]
      simp only [EuclideanSpace.basisFun_apply]
      ring
    _ = _ := physical_single_testing_ball_integral _ hp hκ hρ hcut (d.ξ i) l j

end PlanarArxiv.Construction
