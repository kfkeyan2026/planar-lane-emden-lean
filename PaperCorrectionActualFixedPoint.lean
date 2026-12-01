import CorrectionActualFixedPoint
import PaperNonlinearClosedBackground
import PaperNonlinearActualCorrection
import PaperNonlinearActualCorrection
import NonlinearBCFAugmentedMap
import LinearClosedDirichletGraphBridge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set MeasureTheory
open scoped BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse ProjectedLinear ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original nonlinear correction, including its original moments, is a
zero of the fixed-domain augmented map with total unknown B+w. -/
theorem actual_correction_augmented_zero {N : ℕ} {Ω : Set Plane}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m η C : ℝ} {K : Set (Fin N → Plane)}
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} (w : ActualNonlinearCorrection d χ η C)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (Q : Fin N × Fin 2 → closure Ω →ᵇ ℝ)
    (hQ : ∀ i (x : closure Ω), Q i x = d.testingWeight χ i x) :
    letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
    let W := (closedContinuousDatum hb w.φ w.hφ.continuousOn,
      closedContinuousDatum hb w.ψ w.hψ.continuousOn)
    bcfAugmentedMap d.p (d.κ*d.p) d.hp d.hq G (closedIntegralCLM hΩ hb)
      (d.closedU,d.closedV) Q ((d.closedU,d.closedV)+W,w.c) = 0 := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  intro W
  have hbridge (s : ℝ) (hs : 1 < s) (U V : closure Ω →ᵇ ℝ)
      (u v : Plane → ℝ) (hU : ∀ x : closure Ω, U x=u x)
      (hV : ∀ x : closure Ω, V x=v x) (hu : ContinuousOn u (closure Ω))
      (hpde : IsH01Poisson Ω (fun x => (max (v x) 0)^s+
        ∑ i,w.c i*d.testingWeight χ i x) u) :
      U=G (bcfPositivePower s hs V+bcfFiniteSource Q w.c) := by
    have hsrc : ∀ x (hx : x∈Ω),
        (max (v x) 0)^s+∑ i,w.c i*d.testingWeight χ i x =
          (bcfPositivePower s hs V+bcfFiniteSource Q w.c) ⟨x,subset_closure hx⟩ := by
      intro x hx
      rw [BoundedContinuousFunction.add_apply,bcfFiniteSource_apply,
        BoundedContinuousFunction.sum_apply]
      change (max (v x) 0)^s+_=(max (V ⟨x,subset_closure hx⟩) 0)^s+_
      rw [hV]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,hQ]
    have he := (hG _ _ _ hsrc hu).mpr hpde
    ext x
    rw [hU]
    exact he x
  have hU : d.closedU+W.1 = G (bcfPositivePower d.p d.hp (d.closedV+W.2)+
      bcfFiniteSource Q w.c) :=
    hbridge d.p d.hp _ _ (fun x => d.sumU x+w.φ x) (fun x => d.sumV x+w.ψ x)
      (fun _ => rfl) (fun _ => rfl) w.correctedU_C1.continuousOn w.poissonU
  have hV : d.closedV+W.2 = G (bcfPositivePower (d.κ*d.p) d.hq (d.closedU+W.1)+
      bcfFiniteSource Q w.c) :=
    hbridge (d.κ*d.p) d.hq _ _ (fun x => d.sumV x+w.ψ x) (fun x => d.sumU x+w.φ x)
      (fun _ => rfl) (fun _ => rfl) w.correctedV_C1.continuousOn w.poissonV
  have hmoment : bcfFiniteMoment (closedIntegralCLM hΩ hb) Q W=0 := by
    change finiteClosedOrthogonality hΩ hb Q W=0
    funext i
    rw [finiteClosedOrthogonality_apply]
    calc
      _ = ∫ x in Ω,d.testingWeight χ i x*(w.φ x+w.ψ x) := by
        apply integral_congr_ae
        filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
        rw [closedDatumExtension_apply (Q i) x (subset_closure hx),hQ,
          closedDatumExtension_apply W.1 x (subset_closure hx),
          closedDatumExtension_apply W.2 x (subset_closure hx)]
        rfl
      _ = 0 := w.horth i
  change ((d.closedU+W.1-G (bcfPositivePower d.p d.hp (d.closedV+W.2)+bcfFiniteSource Q w.c),
    d.closedV+W.2-G (bcfPositivePower (d.κ*d.p) d.hq (d.closedU+W.1)+bcfFiniteSource Q w.c)),
    bcfFiniteMoment (closedIntegralCLM hΩ hb) Q ((d.closedU,d.closedV)+W-(d.closedU,d.closedV)))=0
  rw [add_sub_cancel_left,hmoment,← hU,← hV,sub_self,sub_self]
  rfl

end PlanarArxiv.Construction
