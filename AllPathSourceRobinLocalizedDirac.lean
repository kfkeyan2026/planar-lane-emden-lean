import AllPathSourceRobinDiracKernel
import SignedGreenExteriorDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem closedDomain_dirac_weak_tests {Ω : Set E} (f : ℕ→E→ℝ)
    (a : E) (ha : a∈closure Ω)
    (hweak : ∀ψ : E→ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n=>∫y in Ω,ψ y*f n y) atTop (𝓝 (ψ a))) :
    ∀ψ : C(closure Ω,ℝ),Tendsto
      (fun n=>∫y : closure Ω,ψ y*f n y∂closedDomainMeasure Ω) atTop (𝓝 (ψ ⟨a,ha⟩)) := by
  classical
  intro ψ
  let g : E→ℝ := fun y=>if h : y∈closure Ω then ψ ⟨y,h⟩ else 0
  have he (y : closure Ω) : g y=ψ y := by simp [g,y.property]
  have hc : ContinuousOn g (closure Ω) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert ψ.continuous using 1
    ext y
    exact he y
  have hi (n : ℕ) : (∫y : closure Ω,ψ y*f n y∂closedDomainMeasure Ω)=∫y in Ω,g y*f n y := by
    rw [← closedDomain_integral Ω (fun y=>g y*f n y)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by
      change ψ y*f n y=g y*f n y
      rw [he]
  have hg : g a=ψ ⟨a,ha⟩ := he ⟨a,ha⟩
  simpa only [hi,hg] using hweak g hc

/-- Actual source weak convergence to the interior atom gives uniform
convergence of the localized Green derivatives to the same pole derivative. -/
theorem localized_green_gradient_dirac_uniform {Ω K : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (hKc : IsCompact K) (hK : K⊆closure Ω)
    (χ : E→ℝ) (hχ : Continuous χ) (hs : tsupport χ⊆Ω) (hsep : Disjoint K (tsupport χ))
    (f : ℕ→E→ℝ) (hf : ∀n,IntegrableOn (f n) Ω)
    {C : ℝ} (hC : 0≤C) (hmass : ∀n,(∫y in Ω,|f n y|)≤C)
    (a : E) (ha : a∈closure Ω) (hχa : χ a=1)
    (hweak : ∀ψ : E→ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n=>∫y in Ω,ψ y*f n y) atTop (𝓝 (ψ a))) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K,
      ‖fderivWithin ℝ (fun z=>∫y in Ω,(χ y*canonicalGreen hΩ hb hg (z,y))*f n y)
        (closure Ω) x-canonicalSpatialDerivative hΩ hb hg (x,a)‖<ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hf' (n : ℕ) := (closedDomain_integrable_iff Ω (f n)).mpr (hf n)
  have hm' (n : ℕ) : (∫y : closure Ω,|f n y|∂closedDomainMeasure Ω)≤C := by
    rw [closedDomain_integral Ω (fun y=>|f n y|)]
    exact hmass n
  intro ε hε
  have hu := dirac_operator_kernel_integrals_uniform (closedDomainMeasure Ω)
    (fun n y=>f n y) hf' ⟨a,ha⟩ hC hm' (closedDomain_dirac_weak_tests f a ha hweak) _
    (localized_canonicalDerivative_continuous hΩ hb hg hK χ hχ hs hsep) ε hε
  filter_upwards [hu] with n hn
  intro x hx
  have hh := hn ⟨x,hx⟩
  rw [original_localized_green_fderivWithin hΩ hb hg χ hχ hs (hf n) (hK hx)
    (fun ht=>disjoint_left.mp hsep hx ht)]
  rw [closedDomain_operator_integral Ω
    (fun y=>f n y • (χ y • canonicalSpatialDerivative hΩ hb hg (x,y)))] at hh
  simpa only [hχa,one_smul] using hh

end PlanarPDE.AllPathSourceRobin
