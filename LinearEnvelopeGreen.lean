import LinearSourceEnvelope
import SignedGreenComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory Function
open scoped Topology BigOperators ENNReal
namespace RadialPower.LinearInverse
open Residual ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A literal concentration envelope and genuine signed core cancellation
imply exterior C1 convergence of the same original weak Dirichlet solutions.
Weak convergence and exterior norm smallness are derived within the proof. -/
theorem envelope_core_zero_implies_outer_C1 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x) {m σ C ρ:ℝ}
    (hm : 2 < m) (hσ:0<σ) (hC:0≤C) (hρ:0<ρ)
    (δ:ℕ→Fin N→ℝ) (hδ:∀n i,0<δ n i)
    (hδ0:∀i,Tendsto (fun n=>δ n i) atTop (𝓝 0))
    (ξn:ℕ→Fin N→E) (ξ:Fin N→E)
    (hξ:∀i,Tendsto (fun n=>ξn n i) atTop (𝓝 (ξ i)))
    (hinside:∀i,ball (ξ i) ρ⊆Ω)
    (hdisjoint:Pairwise (Disjoint on (fun i=>ball (ξ i) ρ)))
    {a r:ℕ→ℝ} (ha:∀n,0≤a n) (hr:∀n,0≤r n)
    (ha0:Tendsto a atTop (𝓝 0)) (hr0:Tendsto r atTop (𝓝 0))
    {f P:ℕ→E→ℝ} (hf:∀n,ContinuousOn (f n) (closure Ω))
    (hbound:∀ᶠn in atTop,∀x∈Ω,|f n x|≤
      C*(∑i,potentialBubbleTail m (δ n i) (ξn n i) x)+
        a n*residualWeight σ (δ n) (ξn n) x+r n)
    (hcore:∀i,Tendsto (fun n=>∫x in ball (ξ i) ρ,f n x) atTop (𝓝 0))
    (hP:∀n,IsH01Poisson Ω (f n) (P n)) (hPc:∀n,ContinuousOn (P n) (closure Ω)) :
    ∀T:Set E,IsClosed T→T⊆closure Ω→(∀i,ξ i∉T)→
      ∀ε>0,∀ᶠn in atTop,∀x∈T,|P n x|+‖fderivWithin ℝ (P n) (closure Ω) x‖<ε := by
  obtain ⟨hft,⟨D,_hD,hmass⟩,htail⟩:=source_envelope_bounds hΩ.measurableSet hb hm hσ hC
    δ hδ hδ0 ξn ξ hξ ha hr ha0 hr0 hf hbound
  have hfi:∀n,IntegrableOn (f n) Ω := fun n=>
    ((hf n).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hweak:∀ψ:E→ℝ,ContinuousOn ψ (closure Ω)→
      Tendsto (fun n=>∫x in Ω,ψ x*f n x) atTop (𝓝 0) := by
    intro ψ hψ
    obtain ⟨⟨B,hB,hψB⟩,hosc⟩:=SignedGreen.compact_test_bounds_and_oscillation
      hb.isCompact_closure ψ hψ ξ hρ (fun i=>(hinside i).trans subset_closure)
    have hpsi:AEStronglyMeasurable ψ (volume.restrict Ω) :=
      (hψ.mono subset_closure).aestronglyMeasurable hΩ.measurableSet
    have hpsiB:∀ᵐx ∂volume.restrict Ω,|ψ x|≤B :=
      (ae_restrict_mem hΩ.measurableSet).mono (fun x hx=>hψB x (subset_closure hx))
    have hcore':∀i,Tendsto (fun n=>∫x in ball (ξ i) ρ,f n x ∂volume.restrict Ω) atTop (𝓝 0) := by
      intro i
      simpa only [Measure.restrict_restrict_of_subset (hinside i)] using hcore i
    have htail':∀r:ℝ,0<r→Tendsto (fun n=>∫x in (⋃i,ball (ξ i) r)ᶜ,
        |f n x| ∂volume.restrict Ω) atTop (𝓝 0) := by
      intro r hr
      have he (n:ℕ) : (∫x in (⋃i,ball (ξ i) r)ᶜ,|f n x| ∂volume.restrict Ω)=
          ∫x in Ω\⋃i,ball (ξ i) r,|f n x| := by
        rw [Measure.restrict_restrict (MeasurableSet.iUnion (fun _=>measurableSet_ball)).compl]
        have hs:(⋃i,ball (ξ i) r)ᶜ∩Ω=Ω\⋃i,ball (ξ i) r := by ext x; exact and_comm
        rw [hs]
      simpa only [he] using (htail r hr).2
    exact (SignedGreen.test_integral_tendsto_zero (volume.restrict Ω) f ξ ψ hB.le
      hfi hmass hpsi hpsiB hdisjoint hcore' htail' hosc).2
  intro T hT hTO hTξ
  exact (SignedGreen.signed_dirichlet_C1_convergence hΩ hb hgraph hT hTO ξ
    (fun i=>hinside i (mem_ball_self hρ)) hTξ f P hft hmass hweak
    (fun r hr=>(htail r hr).1) hP hPc).2

end RadialPower.LinearInverse
