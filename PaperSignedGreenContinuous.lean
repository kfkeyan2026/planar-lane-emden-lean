import PaperContinuousGreenEstimates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear RadialPower.SignedGreen GreenOperator
local notation "E" => PlanarPDE.Plane

/-- Signed sources need only be continuous on the original closure. The
cutoff core is harmonic near the target and the remainder is small under the
actual uniform C1 Green inverse. No derivatives of the source are assumed. -/
theorem signed_continuous_source_C1 {I : Type*} [Finite I]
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
    (hPc : ∀n,ContinuousOn (P n) (closure Ω)) :
    ∀K : Set E,IsClosed K → K ⊆ closure Ω → (∀i,ξ i∉K) →
      ∀ε>0,∀ᶠn in atTop,∀x∈K,|P n x|+‖fderivWithin ℝ (P n) (closure Ω) x‖<ε := by
  intro K hKc hK hξK
  by_cases hne : Ω.Nonempty
  swap
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    intro ε _
    exact Eventually.of_forall fun _ x hx => False.elim (by simpa [he] using hK hx)
  let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨A,hA,hoperator⟩ := continuous_potential_closed_C1_bound D hg
  obtain ⟨χ,hχ,_hcomp,hχΩ,hsep,hχb,hr,hr0,_hone⟩ :=
    exists_original_domain_source_splitting hΩ hKc ξ hξΩ hξK f hf hsmall
  let core (n : ℕ) := potential D hg (fun y => χ y*f n y)
  let rest (n : ℕ) := potential D hg (fun y => (1-χ y)*f n y)
  have hcoreC n := hoperator (fun y => χ y*f n y) (hχ.continuousOn.mul (hfc n))
  have hrestC n := hoperator (fun y => (1-χ y)*f n y)
    ((continuousOn_const.sub hχ.continuousOn).mul (hfc n))
  let O : Set E := (tsupport χ)ᶜ
  have hO : IsOpen O := (isClosed_tsupport χ).isOpen_compl
  have hcoreH n := weak_poisson_harmonic_where_source_zero hΩ hb hO
    (hcoreC n).2.2.1 (hcoreC n).1 (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy.2,zero_mul])
  have hC : 0≤C := (integral_nonneg (fun _ => abs_nonneg _)).trans (hmass 0)
  have hvalues (T : Set E) (hTc : IsCompact T) (hT : T ⊆ closure Ω∩O) :
      ∀ε>0,∀ᶠn in atTop,∀x∈T,|core n x|<ε :=
    signed_localized_green_values D hg hTc (fun _ hx => (hT hx).1)
      χ hχ hχΩ (Set.disjoint_left.mpr (fun _ hx hs => (hT hx).2 hs))
      f (fun n => (hf n).integrable (by simp)) hC hmass hweak
  have hinterior (T : Set E) (hTc : IsCompact T) (hT : T ⊆ closure Ω∩O) :
      ∀ε>0,∀ᶠn in atTop,∀x∈Ω∩T,‖fderiv ℝ (core n) x‖<ε := by
    apply Concentration.compact_closure_gradient_decay hΩ hO (fun x hx => hg x hx.1)
      core (fun n => (hcoreC n).1.continuousOn)
      (fun n x hx => (hcoreH n x hx).1)
      (fun n x hx => (hcoreC n).2.2.2.1 hx.1) hvalues ?_ hTc hT
    intro S _ hS ε hε
    exact Eventually.of_forall fun n x hx => by
      change |Laplacian.laplacian (core n) x|<ε
      rw [(hcoreH n x ⟨hx.1,(hS hx.2).2⟩).2,abs_zero]
      exact hε
  have hUD := BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hg
  have hK' : K ⊆ closure Ω∩O := fun _ hx =>
    ⟨hK hx,fun hs => Set.disjoint_left.mp hsep hx hs⟩
  have hderiv : ∀ε>0,∀ᶠn in atTop,∀x∈K,
      ‖fderivWithin ℝ (core n) (closure Ω) x‖<ε :=
    Concentration.compact_continuous_gradient_extension_decay hO core
      (fun n x => fderivWithin ℝ (core n) (closure Ω) x)
      (fun n => ((hcoreC n).2.1.continuousOn_fderivWithin hUD (by norm_num)).mono inter_subset_left)
      (fun n x hx => fderivWithin_of_mem_nhds
        (mem_of_superset (hΩ.mem_nhds hx.1) subset_closure))
      hinterior (hb.isCompact_closure.of_isClosed_subset hKc hK) hK'
  have hrestsmall : ∀ε>0,∀ᶠn in atTop,∀x∈closure Ω,
      |rest n x|+‖fderivWithin ℝ (rest n) (closure Ω) x‖<ε := by
    intro ε hε
    have ht : Tendsto (fun n => A*(eLpNorm (fun y => (1-χ y)*f n y) ∞
        (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr0.const_mul A
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
    exact ((hrestC n).2.2.2.2 _ ENNReal.toReal_nonneg
      (memLp_top_ae_abs_bound (hr n)) x hx).trans_lt hn
  have he (n : ℕ) : EqOn (P n) (fun x => core n x+rest n x) (closure Ω) := by
    let F := closedContinuousDatum hb (f n) (hfc n)
    have hF : ∀y (hy : y∈Ω),f n y=F ⟨y,subset_closure hy⟩ := fun _ _ => rfl
    have hh := ((closedGreenOperator_graph D hg) F (f n) (P n) hF (hPc n)).mpr (hP n)
    intro x hx
    have hae : closedDatumExtension F =ᵐ[volume.restrict Ω] f n := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
      rw [closedDatumExtension_apply F y (subset_closure hy)]
      rfl
    rw [hh ⟨x,hx⟩,closedGreenOperator_apply,potential_congr D hg hae]
    exact potential_cutoff_split D hg χ (f n) hχ (fun y _ => hχb y)
      (hf n).1 (memLp_top_ae_abs_bound (hf n)) hx
  intro ε hε
  filter_upwards [hvalues K (hb.isCompact_closure.of_isClosed_subset hKc hK) hK'
    (ε/3) (by positivity),hderiv (ε/3) (by positivity),hrestsmall (ε/3) (by positivity)]
    with n hv hd hrn x hx
  have hdEq : fderivWithin ℝ (P n) (closure Ω) x=
      fderivWithin ℝ (core n) (closure Ω) x+fderivWithin ℝ (rest n) (closure Ω) x := by
    rw [fderivWithin_congr (he n) (he n (hK hx))]
    exact fderivWithin_add (hUD x (hK hx))
      ((hcoreC n).2.1.differentiableOn (by norm_num) x (hK hx))
      ((hrestC n).2.1.differentiableOn (by norm_num) x (hK hx))
  rw [he n (hK hx),hdEq]
  have ha := abs_add_le (core n x) (rest n x)
  have hb' := norm_add_le (fderivWithin ℝ (core n) (closure Ω) x)
    (fderivWithin ℝ (rest n) (closure Ω) x)
  linarith [hv x hx,hd x hx,hrn x (hK hx)]

end PlanarArxiv.Construction
