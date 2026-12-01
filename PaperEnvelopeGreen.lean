import PaperSignedGreenContinuous
import LinearSourceEnvelope
import SignedGreenComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory Function
open scoped Topology BigOperators ENNReal
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower Residual ProjectedLinear ProjectionWeak LinearInverse
local notation "E" => PlanarPDE.Plane

/-- A finite initial segment has no effect on the true closed C1 limit.
This entrance only needs the source C1 condition eventually, as supplied by
the actual projected sequence once both exponents are larger than two. -/
theorem signed_eventually_C1_dirichlet_convergence {I : Type*} [Finite I]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ : I → E) (hξΩ : ∀i,ξ i∈Ω)
    (f P : ℕ → E → ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict Ω))
    (hfc : ∀n,ContinuousOn (f n) (closure Ω))
    (hf1 : ∀ᶠn in atTop,ContDiffOn ℝ 1 (f n) Ω)
    {C : ℝ} (hmass : ∀n,(∫y in Ω,|f n y|) ≤ C)
    (hweak : ∀ψ : E → ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n => ∫y in Ω,ψ y*f n y) atTop (𝓝 0))
    (hsmall : ∀r : ℝ,0<r → Tendsto
      (fun n => (eLpNorm (f n) ∞
        (volume.restrict (Ω \ ⋃i,ball (ξ i) r))).toReal) atTop (𝓝 0))
    (hP : ∀n,IsH01Poisson Ω (f n) (P n))
    (hPc : ∀n,ContinuousOn (P n) (closure Ω)) :
    ∀K : Set E,IsClosed K → K ⊆ closure Ω → (∀i,ξ i∉K) →
      ∀ε>0,∀ᶠn in atTop,∀x∈K,|P n x|+‖fderivWithin ℝ (P n) (closure Ω) x‖<ε := by
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hf1
  have htail := (signed_continuous_dirichlet_C1 hΩ hb hg ξ hξΩ
    (fun n => f (n+n₀)) (fun n => P (n+n₀)) (fun n => hf (n+n₀))
    (fun n => hfc (n+n₀)) (fun n => hn₀ (n+n₀) (Nat.le_add_left _ _))
    (fun n => hmass (n+n₀))
    (fun ψ hψ => (hweak ψ hψ).comp (tendsto_add_atTop_nat n₀))
    (fun r hr => (hsmall r hr).comp (tendsto_add_atTop_nat n₀))
    (fun n => hP (n+n₀)) (fun n => hPc (n+n₀))).2
  intro K hKc hK hξK ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (htail K hKc hK hξK ε hε)
  refine eventually_atTop.mpr ⟨N+n₀,?_⟩
  intro n hn x hx
  have h := hN (n-n₀) (by omega) x hx
  simpa only [Nat.sub_add_cancel (by omega : n₀≤n)] using h

/-- A literal concentration envelope and genuine signed core cancellation
imply exterior C1 convergence of the same original weak Dirichlet solutions.
Weak convergence and exterior norm smallness are derived within the proof. -/
theorem envelope_core_zero_implies_outer_C1 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) {m σ C ρ:ℝ}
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
  exact signed_continuous_source_C1 hΩ hb hgraph ξ
    (fun i=>hinside i (mem_ball_self hρ)) f P hft hf hmass hweak
    (fun r hr=>(htail r hr).1) hP hPc T hT hTO hTξ

end PlanarArxiv.Construction
