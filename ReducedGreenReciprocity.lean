import SignedGreenLocalizedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectionWeak MatchingGreen SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Reciprocity comes from testing the two actual weak Poisson equations
against their genuine zero-trace solutions. -/
theorem actual_poisson_reciprocity {Ω : Set E} {f g u v : E→ℝ}
    (hu : IsH01Poisson Ω f u) (hv : IsH01Poisson Ω g v) :
    IntegrableOn (fun x=>f x*v x) Ω ∧ IntegrableOn (fun x=>g x*u x) Ω ∧
      (∫x in Ω,f x*v x)=(∫x in Ω,g x*u x) := by
  let wu:=DeGiorgi.MemW1p.someWitness hu.1.1
  let wv:=DeGiorgi.MemW1p.someWitness hv.1.1
  have h₁:=hu.2 wu v hv.1 wv
  have h₂:=hv.2 wv u hu.1 wu
  refine ⟨h₁.1,h₂.1,h₁.2.symm.trans ?_⟩
  rw [show (fun x=>⟪wu.weakGrad x,wv.weakGrad x⟫_ℝ)=
    (fun x=>⟪wv.weakGrad x,wu.weakGrad x⟫_ℝ) from funext (fun x=>real_inner_comm _ _)]
  exact h₂.2

/-- Actual canonical Green potentials satisfy reciprocity for all compact
continuous sources; all integrability follows from the genuine H01 equations. -/
theorem actual_canonical_green_test_reciprocity {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (f g:E→ℝ) (hf:Continuous f) (hfc:HasCompactSupport f) (hfs:tsupport f⊆Ω)
    (hg':Continuous g) (hgc:HasCompactSupport g) (hgs:tsupport g⊆Ω) :
    IntegrableOn (fun x=>f x*(∫y in Ω,g y*canonicalGreen hΩ hb hg (x,y))) Ω ∧
    IntegrableOn (fun x=>g x*(∫y in Ω,f y*canonicalGreen hΩ hb hg (x,y))) Ω ∧
    (∫x in Ω,f x*(∫y in Ω,g y*canonicalGreen hΩ hb hg (x,y)))=
      ∫x in Ω,g x*(∫y in Ω,f y*canonicalGreen hΩ hb hg (x,y)) := by
  have hfP:=localized_canonicalGreen_isH01Poisson hΩ hb hg f hf hfc hfs
    (f:=fun _=>1) aestronglyMeasurable_const (by norm_num : (0:ℝ)≤1)
    (Eventually.of_forall (fun _=>by norm_num))
  have hgP:=localized_canonicalGreen_isH01Poisson hΩ hb hg g hg' hgc hgs
    (f:=fun _=>1) aestronglyMeasurable_const (by norm_num : (0:ℝ)≤1)
    (Eventually.of_forall (fun _=>by norm_num))
  simp only [mul_one] at hfP hgP
  exact actual_poisson_reciprocity hfP hgP

end RadialPower.ReducedEquations
