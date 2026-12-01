import CorrectionBCFDirichletDerivative
import LinearClosedDirichletGraphBridge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology BigOperators BoundedContinuousFunction

namespace RadialPower.TransportCorrection
open NonlinearFixedPoint ProjectedLinear ProjectionWeak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Ordinary parameter differentiation of the original fixed-domain equations
gives a genuine weak Poisson equation for the correction derivative. The
moving multiplier basis contributes both c'Q and cQ'. -/
theorem differentiated_correction_isH01Poisson
    {Ω : Set Plane} [CompactSpace (closure Ω)] {ι : Type*} [Fintype ι]
    (p : ℝ) (hp : 1 < p)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (a v B s : ℝ → closure Ω →ᵇ ℝ)
    (Q : ℝ → ι → closure Ω →ᵇ ℝ) (c : ℝ → ι → ℝ)
    (da dv dB ds : closure Ω →ᵇ ℝ) (DQ : ι → closure Ω →ᵇ ℝ)
    (dc : ι → ℝ) (t₀ : ℝ)
    (ha : HasDerivAt a da t₀) (hv : HasDerivAt v dv t₀)
    (hB : HasDerivAt B dB t₀) (hs : HasDerivAt s ds t₀)
    (hQ : ∀ i, HasDerivAt (fun t => Q t i) (DQ i) t₀)
    (hc : ∀ i, HasDerivAt (fun t => c t i) (dc i) t₀)
    (heq : ∀ᶠ t in 𝓝 t₀,
      a t=G (bcfPositivePower p hp (v t)+bcfFiniteSource (Q t) (c t)))
    (hbackground : ∀ᶠ t in 𝓝 t₀, B t=G (s t)) :
    HasDerivAt (fun t => a t-B t) (da-dB) t₀ ∧
    IsH01Poisson Ω
      (fun x => p*(max (closedDatumExtension (v t₀) x) 0)^(p-1)*closedDatumExtension dv x+
        ∑ i,dc i*closedDatumExtension (Q t₀ i) x+
        ∑ i,c t₀ i*closedDatumExtension (DQ i) x-closedDatumExtension ds x)
      (fun x => closedDatumExtension da x-closedDatumExtension dB x) := by
  have hda := differentiated_bcf_dirichlet_equation p hp G a v Q c da dv DQ dc t₀
    ha hv hQ hc heq
  have hdB : dB=G ds := hB.unique
    ((G.hasFDerivAt.comp_hasDerivAt t₀ hs).congr_of_eventuallyEq hbackground)
  let F := bcfPowerCoefficient p hp (v t₀)*dv+
    bcfFiniteSource (Q t₀) dc+bcfFiniteSource DQ (c t₀)-ds
  refine ⟨ha.sub hB,?_⟩
  apply (hG F _ _ ?_
    ((closedDatumExtension da).continuous.sub (closedDatumExtension dB).continuous).continuousOn).mp
  · intro x
    change closedDatumExtension da x-closedDatumExtension dB x=G F x
    rw [closedDatumExtension_apply da x x.property,
      closedDatumExtension_apply dB x x.property,hda,hdB]
    simp only [F,map_sub,BoundedContinuousFunction.sub_apply]
  · intro x hx
    simp only [F,closedDatumExtension_apply _ x (subset_closure hx),
      BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.add_apply,
      BoundedContinuousFunction.mul_apply,bcfPowerCoefficient_apply,
      bcfFiniteSource_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul]

end RadialPower.TransportCorrection
