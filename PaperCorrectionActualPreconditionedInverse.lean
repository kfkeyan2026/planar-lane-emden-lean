import CorrectionActualPreconditionedInverse
import PaperNonlinearClosedBackground
import PaperNonlinearActualCorrection
import CorrectionPrescribedDirichletBridge
import TransportPreconditionedAugmentedEquiv
import PaperSharpActualPrescribedOperator
import NonlinearBCFAugmentedDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual sharp PDE inverse makes the genuine total-unknown nonlinear
Jacobian invertible for a single fixed-domain Dirichlet operator. No Laplacian
is applied to an arbitrary continuous datum. -/
theorem actual_preconditioned_augmented_inverse {N : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l t ρ H Cg Cr σ η M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l t) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2) (hM : 0 < M)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1)
    (hcut : ∀ s, 3*ρ ≤ s → χ s = 0)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G) :
    letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
    ∃ P : ℝ, 0 < P ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K, P ≤ d.p →
      ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η →
      let Q := fun i => closedContinuousDatum hb (d.testingWeight χ i)
        (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn
      (bcfAugmentedDerivative d.p (d.κ*d.p) d.hp d.hq G (closedIntegralCLM hΩ hb)
        Q ((d.closedU,d.closedV)+z)).IsInvertible := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P,hP,hall⟩ := actual_sharp_prescribed_moment_operator
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2
    hη hη1 hηm hM hχb hχ hnear hone hcut
  refine ⟨P,hP,?_⟩
  intro d hd z hz Q
  obtain ⟨S,hS⟩ := hall d hd z hz
  let A := bcfPowerCoefficient d.p d.hp (d.closedV+z.2)
  let B := bcfPowerCoefficient (d.κ*d.p) d.hq (d.closedU+z.1)
  have hA (x : closure Ω) : A x=d.sharpPotentialU z x := by
    rw [bcfPowerCoefficient_apply]
    simp only [BoundedContinuousFunction.add_apply,ActualLinearBackground.sharpPotentialU,
      closedDatumExtension_apply _ x x.property]
    rfl
  have hB (x : closure Ω) : B x=d.sharpPotentialV z x := by
    rw [bcfPowerCoefficient_apply]
    simp only [BoundedContinuousFunction.add_apply,ActualLinearBackground.sharpPotentialV,
      closedDatumExtension_apply _ x x.property]
    rfl
  have hQ (i) (x : closure Ω) : Q i x=d.testingWeight χ i x := rfl
  let L : ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) →L[ℝ]
      ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) :=
    ((ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) A).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) B).comp (ContinuousLinearMap.fst ℝ _ _))
  let QL := (finiteClosedSource Q).prod (finiteClosedSource Q)
  let ML := finiteClosedOrthogonality hΩ hb Q
  let GP := G.prodMap G
  have hforward : ∀ f, ∀ r,
      (S (f,r)).1=GP (L (S (f,r)).1+f+QL (S (f,r)).2) ∧ ML (S (f,r)).1=r := by
    intro f r
    have hh := prescribed_solution_fixed_dirichlet hΩ hb G hG A B Q
      (d.sharpPotentialU z) (d.sharpPotentialV z) (d.testingWeight χ) hA hB hQ
      f.1 f.2 (S (f,r)).1.1 (S (f,r)).1.2 (S (f,r)).2 r (hS (f,r)).1
    exact ⟨Prod.ext hh.1 hh.2.1,hh.2.2⟩
  have hker : ∀ u, ∀ c, u=GP (L u+QL c) → ML u=0 → u=0 ∧ c=0 := by
    intro u c hu hmom
    have hu' := congrArg Prod.fst hu
    have hv' := congrArg Prod.snd hu
    change u.1=G (A*u.2+finiteClosedSource Q c) at hu'
    change u.2=G (B*u.1+finiteClosedSource Q c) at hv'
    have hc := closed_fixed_point_is_coupled_solution hΩ hb G hG A B Q
      (d.sharpPotentialU z) (d.sharpPotentialV z) (d.testingWeight χ) hA hB hQ
      0 0 u.1 u.2 c (by simpa only [map_zero,add_zero] using hu')
      (by simpa only [map_zero,add_zero] using hv') hmom
    have hs : d.SharpSolution z χ (closedDatumExtension 0) (closedDatumExtension 0)
        (closedDatumExtension u.1) (closedDatumExtension u.2) c 0 :=
      prescribedCoupled_zero_iff.mpr hc
    obtain ⟨heu,hev,hec⟩ := (hS ((0,0),0)).2 _ _ _ hs
    have hs0 : S ((0,0),0)=0 := S.map_zero
    rw [hs0] at heu hev hec
    refine ⟨Prod.ext ?_ ?_,hec⟩
    · ext x
      simpa only [Prod.fst_zero,closedDatumExtension_apply _ x x.property] using heu x.property
    · ext x
      simpa only [Prod.snd_zero,Prod.fst_zero,closedDatumExtension_apply _ x x.property] using hev x.property
  obtain ⟨e,he,_hinverse⟩ := preconditioned_augmented_equiv_of_inverse GP L QL ML S hforward hker
  refine ⟨e,?_⟩
  apply ContinuousLinearMap.ext
  intro w
  rw [ContinuousLinearEquiv.coe_coe,he w.1 w.2]
  rfl

end PlanarArxiv.Construction
