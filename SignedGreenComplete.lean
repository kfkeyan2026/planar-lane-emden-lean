import SignedGreenDirichletConvergence
import SignedGreenVariableCoreRadii

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal
namespace RadialPower.SignedGreen
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Literal C1 convergence of the actual uniquely determined Dirichlet inverse,
on every closed subset of the original closure separated from the finite poles. -/
def SignedGreenConclusion {I : Type*} (Ω : Set E) (f : ℕ → E → ℝ) (ξ : I → E) : Prop :=
  ∃P : ℕ → E → ℝ,
    (∀n,ContDiffOn ℝ 1 (P n) (closure Ω) ∧ IsH01Poisson Ω (f n) (P n) ∧
      EqOn (P n) (fun _=>0) (frontier Ω) ∧
      ∀Q : E → ℝ,IsH01Poisson Ω (f n) Q → Q =ᵐ[volume.restrict Ω] P n) ∧
    ∀K : Set E,IsClosed K → K⊆closure Ω → (∀i,ξ i∉K) →
      ∀ε>0,∀ᶠn in atTop,∀x∈K,|P n x|+‖fderivWithin ℝ (P n) (closure Ω) x‖<ε

/-- Original Lemma 3.2, first assertion: merely L-infinity signed sources,
uniform total variation, signed weak convergence and exterior L-infinity
smallness imply actual C1 convergence of their Dirichlet inverse. -/
theorem signed_green {I : Type*} [Finite I]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (ξ : I → E) (hξΩ : ∀i,ξ i∈Ω)
    (f : ℕ → E → ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict Ω))
    {C : ℝ} (hmass : ∀n,(∫y in Ω,|f n y|)≤C)
    (hweak : ∀ψ : E → ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n=>∫y in Ω,ψ y*f n y) atTop (𝓝 0))
    (hsmall : ∀r : ℝ,0<r → Tendsto
      (fun n=>(eLpNorm (f n) ∞ (volume.restrict (Ω\⋃i,ball (ξ i) r))).toReal) atTop (𝓝 0)) :
    SignedGreenConclusion Ω f ξ :=
  exists_signed_dirichlet_C1_convergence hΩ hb hgraph ξ hξΩ f hf hmass hweak hsmall

/-- Original sufficient condition: the literal two-stage absolute tightness
and signed cancellation in fixed disjoint interior core balls imply weak signed
measure convergence. With the original exterior smallness, the same actual
Dirichlet sequence satisfies the complete C1 conclusion, without first moments. -/
theorem signed_green_of_absolute_tightness {I : Type*} [Fintype I]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (ξ : I → E) (ξn : I → ℕ → E) (δ : I → ℕ → ℝ)
    (r : I → ℝ) (hr : ∀i,0<r i)
    (hinside : ∀i,ball (ξ i) (r i)⊆Ω)
    (hdisjoint : Pairwise (Disjoint on (fun i=>ball (ξ i) (r i))))
    (f : ℕ → E → ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict Ω))
    {C : ℝ} (hmass : ∀n,(∫y in Ω,|f n y|)≤C)
    (hξ : ∀i,Tendsto (ξn i) atTop (𝓝 (ξ i)))
    (hδ : ∀i,Tendsto (δ i) atTop (𝓝 0))
    (htight : Tendsto (fun R : ℝ=>Filter.limsup
      (fun n=>∫x in Ω\⋃i,ball (ξn i n) (R*δ i n),|f n x|) atTop) atTop (𝓝 0))
    (hcore : ∀i,Tendsto (fun n=>∫x in ball (ξ i) (r i),f n x) atTop (𝓝 0))
    (hsmall : ∀a : ℝ,0<a → Tendsto
      (fun n=>(eLpNorm (f n) ∞ (volume.restrict (Ω\⋃i,ball (ξ i) a))).toReal) atTop (𝓝 0)) :
    (∀ψ : E → ℝ,ContinuousOn ψ (closure Ω) →
      (∀n,IntegrableOn (fun x=>ψ x*f n x) Ω) ∧
      Tendsto (fun n=>∫x in Ω,ψ x*f n x) atTop (𝓝 0)) ∧
      SignedGreenConclusion Ω f ξ := by
  have hw := continuous_tests_of_fixed_core_balls volume hΩ.measurableSet hb.isCompact_closure
    f ξ ξn δ r hr hinside hdisjoint hf hmass hξ hδ htight hcore
  exact ⟨hw,signed_green hΩ hb hgraph ξ (fun i=>hinside i (mem_ball_self (hr i)))
    f hf hmass (fun ψ hψ=>(hw ψ hψ).2) hsmall⟩

end RadialPower.SignedGreen
