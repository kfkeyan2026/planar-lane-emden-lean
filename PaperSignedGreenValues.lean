import PaperGreenCutoffSplit
import PaperClosedDirichletGraph
import SignedGreenCompactKernelFamily
import SignedGreenOriginalDomainMeasure
import SignedGreenCoreRemainder
import SignedGreenLinftyDirichlet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear RadialPower.SignedGreen
open GreenOperator
local notation "E" => PlanarPDE.Plane

/-- Signed weak convergence is uniform for the actual cutoff Perron kernels
on a compact subset of the original C2 closed domain. -/
theorem signed_localized_green_values (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {K : Set E} (hKc : IsCompact K) (hK : K ⊆ closure D.region)
    (χ : E → ℝ) (hχ : Continuous χ) (hχΩ : tsupport χ ⊆ D.region)
    (hsep : Disjoint K (tsupport χ))
    (f : ℕ → E → ℝ) (hf : ∀n,IntegrableOn (f n) D.region)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀n,(∫y in D.region,|f n y|) ≤ C)
    (hweak : ∀ψ : E → ℝ,ContinuousOn ψ (closure D.region) →
      Tendsto (fun n => ∫y in D.region,ψ y*f n y) atTop (𝓝 0)) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K,
      |potential D hg (fun y => χ y*f n y) x| < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  have hf' n := (closedDomain_integrable_iff D.region (f n)).mpr (hf n)
  have hm' n : (∫y : closure D.region,|f n y| ∂closedDomainMeasure D.region) ≤ C := by
    rw [closedDomain_integral D.region (fun y => |f n y|)]
    exact hmass n
  have hh := (signed_kernel_integrals_uniform (closedDomainMeasure D.region)
    (fun n y => f n y) hf' hC hm' (closedDomain_weak_tests f hweak) _
    (Concentration.closure_cutoff_green_continuous D hg hK χ hχ hχΩ hsep)).2
  intro ε hε
  filter_upwards [hh ε hε] with n hn x hx
  have he := hn ⟨x,hx⟩
  rw [closedDomain_integral D.region
    (fun y => (χ y*Perron.green D hg x y)*f n y)] at he
  rw [potential_cutoff_eq D hg χ (f n) (hK hx)
    (fun hs => Set.disjoint_left.mp hsep hx hs)]
  exact he

/-- Essential-supremum decay controls the true Green potential uniformly on
the whole closure, without differentiating a boundary Green kernel. -/
theorem linfty_small_green_values (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (f : ℕ → E → ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict D.region))
    (hsmall : Tendsto (fun n => (eLpNorm (f n) ∞ (volume.restrict D.region)).toReal)
      atTop (𝓝 0)) :
    ∀ε>0,∀ᶠn in atTop,∀x∈closure D.region,|potential D hg (f n) x| < ε := by
  apply uniformly_small_source_potentials D hg f (fun n => (hf n).1)
  intro ε hε
  filter_upwards [hsmall.eventually (gt_mem_nhds hε)] with n hn
  exact (memLp_top_ae_abs_bound (hf n)).mono (fun _ hy => hy.trans hn.le)

/-- Actual signed Green potentials vanish on every closed set separated
from the finite concentration centers, under the original C2 geometry. -/
theorem signed_green_potentials_C0 {I : Type*} [Finite I]
    (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (ξ : I → E) (hξΩ : ∀i,ξ i∈D.region)
    (f : ℕ → E → ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict D.region))
    {C : ℝ} (hmass : ∀n,(∫y in D.region,|f n y|) ≤ C)
    (hweak : ∀ψ : E → ℝ,ContinuousOn ψ (closure D.region) →
      Tendsto (fun n => ∫y in D.region,ψ y*f n y) atTop (𝓝 0))
    (hsmall : ∀r : ℝ,0<r → Tendsto
      (fun n => (eLpNorm (f n) ∞
        (volume.restrict (D.region \ ⋃i,ball (ξ i) r))).toReal) atTop (𝓝 0))
    {K : Set E} (hKc : IsClosed K) (hK : K ⊆ closure D.region)
    (hξK : ∀i,ξ i∉K) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K,|potential D hg (f n) x| < ε := by
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  obtain ⟨χ,hχ,_hc,hχΩ,hsep,hχb,hr,hr0,_hone⟩ :=
    exists_original_domain_source_splitting D.isOpen hKc ξ hξΩ hξK f hf hsmall
  have hC : 0 ≤ C := (integral_nonneg (fun _ => abs_nonneg _)).trans (hmass 0)
  have hcore := signed_localized_green_values D hg (D.compact.of_isClosed_subset hKc hK)
    hK χ hχ hχΩ hsep f (fun n => (hf n).integrable (by simp)) hC hmass hweak
  have hrest := linfty_small_green_values D hg _ hr hr0
  intro ε hε
  filter_upwards [hcore (ε/2) (half_pos hε),hrest (ε/2) (half_pos hε)] with n hn hrn x hx
  rw [potential_cutoff_split D hg χ (f n) hχ (fun y _ => hχb y)
    (hf n).1 (memLp_top_ae_abs_bound (hf n)) (hK hx)]
  exact (abs_add_le _ _).trans_lt (by linarith [hn x hx,hrn x (hK hx)])

/-- The C0 conclusion concerns the same continuous weak Dirichlet solution,
not a newly postulated representative or a replacement source. -/
theorem signed_continuous_dirichlet_C0 {I : Type*} [Finite I]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ : I → E) (hξΩ : ∀i,ξ i∈Ω)
    (f P : ℕ → E → ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict Ω))
    (hfc : ∀n,ContinuousOn (f n) (closure Ω))
    {C : ℝ} (hmass : ∀n,(∫y in Ω,|f n y|) ≤ C)
    (hweak : ∀ψ : E → ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n => ∫y in Ω,ψ y*f n y) atTop (𝓝 0))
    (hsmall : ∀r : ℝ,0<r → Tendsto
      (fun n => (eLpNorm (f n) ∞
        (volume.restrict (Ω \ ⋃i,ball (ξ i) r))).toReal) atTop (𝓝 0))
    (hP : ∀n,IsH01Poisson Ω (f n) (P n))
    (hPc : ∀n,ContinuousOn (P n) (closure Ω))
    {K : Set E} (hKc : IsClosed K) (hK : K ⊆ closure Ω) (hξK : ∀i,ξ i∉K) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K,|P n x| < ε := by
  by_cases hne : Ω.Nonempty
  · let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
    have he (n : ℕ) (x : E) (hx : x∈closure Ω) : P n x=potential D hg (f n) x := by
      let F := closedContinuousDatum hb (f n) (hfc n)
      have hF : ∀y (hy : y∈Ω),f n y=F ⟨y,subset_closure hy⟩ := fun _ _ => rfl
      have hh := ((closedGreenOperator_graph D hg) F (f n) (P n) hF (hPc n)).mpr (hP n)
      rw [hh ⟨x,hx⟩,closedGreenOperator_apply]
      apply potential_congr D hg
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
      rw [closedDatumExtension_apply F y (subset_closure hy)]
      rfl
    intro ε hε
    filter_upwards [signed_green_potentials_C0 D hg ξ hξΩ f hf hmass hweak hsmall
      hKc hK hξK ε hε] with n hn x hx
    rw [he n x (hK hx)]
    exact hn x hx
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    intro ε _
    exact Eventually.of_forall fun _ x hx => False.elim (by simpa [he] using hK hx)

end PlanarArxiv.Construction
