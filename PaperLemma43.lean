import PaperSignedBoundedGreen
import SignedGreenComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear RadialPower.SignedGreen GreenOperator
local notation "E" => PlanarPDE.Plane

/-- A true closed-C1 Dirichlet representative for every essentially bounded
source, including empty domains; every variational solution agrees a.e. -/
theorem exists_bounded_dirichlet_C1 {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (f : E→ℝ) (hf : MemLp f ∞ (volume.restrict Ω)) :
    ∃P : E→ℝ,ContDiffOn ℝ 1 P (closure Ω) ∧ IsH01Poisson Ω f P ∧
      EqOn P (fun _=>0) (frontier Ω) ∧
      ∀Q : E→ℝ,IsH01Poisson Ω f Q → Q =ᵐ[volume.restrict Ω] P := by
  by_cases hne : Ω.Nonempty
  · let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
    obtain ⟨_,_,hmain⟩ := bounded_potential_closed_C1_bound D hg
    obtain ⟨_,hP1,hP,hPz,_⟩ := hmain f hf
    exact ⟨potential D hg f,hP1,hP,hPz,fun Q hQ => hQ.ae_unique hΩ hb hP⟩
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨v,hv,_⟩ := l2_poisson_exists_unique hΩ hb
      (show MemLp f 2 (volume.restrict Ω) by simp [he])
    have hP : IsH01Poisson Ω f (fun _=>0) := hv.congr_ae (by simp [Filter.EventuallyEq,he])
    exact ⟨fun _=>0,contDiffOn_const,hP,fun _ _=>rfl,fun Q hQ => hQ.ae_unique hΩ hb hP⟩

/-- Lemma 4.3, first assertion, under the original L-infinity source
hypothesis. The same actual inverse converges on every closed target,
including a target consisting entirely of boundary points. -/
theorem lemma_4_3 {I : Type*} [Finite I]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ : I→E) (hξΩ : ∀i,ξ i∈Ω)
    (f : ℕ→E→ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict Ω))
    {C : ℝ} (hmass : ∀n,(∫y in Ω,|f n y|)≤C)
    (hweak : ∀ψ : E→ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n=>∫y in Ω,ψ y*f n y) atTop (𝓝 0))
    (hsmall : ∀r : ℝ,0<r → Tendsto
      (fun n=>(eLpNorm (f n) ∞ (volume.restrict (Ω\⋃i,ball (ξ i) r))).toReal) atTop (𝓝 0)) :
    SignedGreenConclusion Ω f ξ := by
  choose P hP1 hP hPz hPunique using (fun n=>exists_bounded_dirichlet_C1 hΩ hb hg (f n) (hf n))
  refine ⟨P,fun n=>⟨hP1 n,hP n,hPz n,hPunique n⟩,?_⟩
  exact signed_bounded_source_C1 hΩ hb hg ξ hξΩ f P hf hmass hweak hsmall
    hP (fun n=>(hP1 n).continuousOn)

/-- Lemma 4.3, second assertion: the literal iterated limsup absolute
tightness and cancellation on fixed disjoint interior balls supply signed
weak convergence. No first moments, source continuity or uniform source
L-infinity bound are assumed. -/
theorem lemma_4_3_of_absolute_tightness {I : Type*} [Fintype I]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ : I→E) (ξn : I→ℕ→E) (δ : I→ℕ→ℝ)
    (r : I→ℝ) (hr : ∀i,0<r i)
    (hinside : ∀i,ball (ξ i) (r i)⊆Ω)
    (hdisjoint : Pairwise (Disjoint on (fun i=>ball (ξ i) (r i))))
    (f : ℕ→E→ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict Ω))
    {C : ℝ} (hmass : ∀n,(∫y in Ω,|f n y|)≤C)
    (hξ : ∀i,Tendsto (ξn i) atTop (𝓝 (ξ i)))
    (hδ : ∀i,Tendsto (δ i) atTop (𝓝 0))
    (htight : Tendsto (fun R : ℝ=>Filter.limsup
      (fun n=>∫x in Ω\⋃i,ball (ξn i n) (R*δ i n),|f n x|) atTop) atTop (𝓝 0))
    (hcore : ∀i,Tendsto (fun n=>∫x in ball (ξ i) (r i),f n x) atTop (𝓝 0))
    (hsmall : ∀a : ℝ,0<a → Tendsto
      (fun n=>(eLpNorm (f n) ∞ (volume.restrict (Ω\⋃i,ball (ξ i) a))).toReal) atTop (𝓝 0)) :
    (∀ψ : E→ℝ,ContinuousOn ψ (closure Ω) →
      (∀n,IntegrableOn (fun x=>ψ x*f n x) Ω) ∧
      Tendsto (fun n=>∫x in Ω,ψ x*f n x) atTop (𝓝 0)) ∧
      SignedGreenConclusion Ω f ξ := by
  have hw := continuous_tests_of_fixed_core_balls volume hΩ.measurableSet hb.isCompact_closure
    f ξ ξn δ r hr hinside hdisjoint hf hmass hξ hδ htight hcore
  exact ⟨hw,lemma_4_3 hΩ hb hg ξ (fun i=>hinside i (mem_ball_self (hr i)))
    f hf hmass (fun ψ hψ=>(hw ψ hψ).2) hsmall⟩

end PlanarArxiv.Construction
