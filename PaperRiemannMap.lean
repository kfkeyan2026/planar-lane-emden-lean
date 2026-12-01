import OAI.Analysis.Crouzeix.Riemann
import PaperPerron

/-! Actual Riemann maps for the manuscript's bounded simply connected domain.
The open inverse argument is adapted from OAI/Analysis/HotSpots/Riemann.lean
at OAI revision 3344da59991ed94f9ba711217b29c1d760badfa6. The map itself is
the proved OAI Crouzeix extremal map. Boundary regularity is not claimed here.
Retain the upstream OAI and inherited Mathlib attribution and licenses. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric Complex Function
open scoped Topology
namespace PlanarArxiv.Conformal

lemma analytic_inverse_openPartialHomeomorph (e : OpenPartialHomeomorph ℂ ℂ)
    (hc : IsPreconnected e.source) (hd : DifferentiableOn ℂ e e.source)
    {a : ℂ} (ha : a ∈ e.source) (hda : deriv e a ≠ 0) :
    DifferentiableOn ℂ e.symm e.target ∧ ∀ x ∈ e.source, deriv e x ≠ 0 := by
  have han := hd.analyticOnNhd e.open_source
  have hinv (x : ℂ) (hx : x ∈ e.source) : AnalyticAt ℂ e.symm (e x) := by
    have hdn : ∀ᶠ z in 𝓝[≠] x, deriv e z ≠ 0 := by
      rcases (han.deriv x hx).eventually_eq_zero_or_eventually_ne_zero with he | he
      · have hzero := han.deriv.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx he
        exact (hda (hzero ha)).elim
      · exact he
    have ht : Tendsto e.symm (𝓝[≠] e x) (𝓝[≠] x) := by
      have ht0 : Tendsto e.symm (𝓝[≠] e x) (𝓝[≠] e.symm (e x)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(e.continuousAt_symm (e.map_source hx)).tendsto.mono_left nhdsWithin_le_nhds,
          e.symm.eventually_ne_nhdsWithin (e.map_source hx)⟩
      simpa only [e.left_inv hx] using ht0
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ (e.continuousAt_symm (e.map_source hx))
    filter_upwards [ht.eventually hdn,eventually_nhdsWithin_of_eventually_nhds
      (e.open_target.mem_nhds (e.map_source hx))] with y hdy hy
    exact (e.hasDerivAt_symm hy hdy
      ((hd (e.symm y) (e.map_target hy)).differentiableAt
        (e.open_source.mem_nhds (e.map_target hy))).hasDerivAt).differentiableAt
  refine ⟨?_,?_⟩
  · intro y hy
    have hh := hinv (e.symm y) (e.map_target hy)
    rw [e.right_inv hy] at hh
    exact hh.differentiableAt.differentiableWithinAt
  · intro x hx
    have hcomp := (hinv x hx).differentiableAt.hasDerivAt.comp x
      ((hd x hx).differentiableAt (e.open_source.mem_nhds hx)).hasDerivAt
    have heq : deriv e.symm (e x) * deriv e x = 1 :=
      hcomp.unique ((hasDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inverse hx))
    intro he
    rw [he,mul_zero] at heq
    exact zero_ne_one heq

lemma exists_biholomorphic_inverse {U V : Set ℂ} (ho : IsOpen U)
    (hc : IsPreconnected U) {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f U)
    (hfb : BijOn f U V) {a : ℂ} (ha : a ∈ U) (hda : deriv f a ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (e : ℂ → ℂ)=f ∧ e.source=U ∧ e.target=V ∧
      DifferentiableOn ℂ e.symm V ∧ (∀ x ∈ U, deriv f x ≠ 0) := by
  have hop : ∀ s ⊆ U, IsOpen s → IsOpen (f '' s) := by
    rcases (hfd.analyticOnNhd ho).is_constant_or_isOpen hc with h | h
    · obtain ⟨c,he⟩ := h
      have hg : f =ᶠ[𝓝 a] fun _ => c := by
        filter_upwards [ho.mem_nhds ha] with z hz
        exact he z hz
      exact (hda (by rw [hg.deriv_eq,deriv_const])).elim
    · exact h
  have hrestrict : IsOpenMap (U.domRestrict f) := by
    intro s hs
    have hsub : Subtype.val '' s ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
    change IsOpen ((fun x : U => f x) '' s)
    simpa only [image_image,comp_def] using hop (Subtype.val '' s) hsub (ho.isOpenMap_subtype_val s hs)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hfb.toPartialEquiv f U V)
    hfd.continuousOn hrestrict ho
  have he : (e : ℂ → ℂ)=f := rfl
  have hes : e.source=U := rfl
  have het : e.target=V := rfl
  have hh := analytic_inverse_openPartialHomeomorph e hc hfd ha hda
  exact ⟨e,he,hes,het,hh.1,hh.2⟩

theorem exists_disk_biholomorphism {U : Set ℂ} (ho : IsOpen U)
    (hs : IsSimplyConnected U) (hne : U.Nonempty) (hb : Bornology.IsBounded U) :
    ∃ Φ : OpenPartialHomeomorph ℂ ℂ, Φ.source = ball 0 1 ∧ Φ.target = U ∧
      DifferentiableOn ℂ Φ (ball 0 1) ∧ DifferentiableOn ℂ Φ.symm U ∧
      (∀ z ∈ ball (0:ℂ) 1, deriv Φ z ≠ 0) ∧
      (∀ w ∈ U, deriv Φ.symm w ≠ 0) := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨f,hf,hda,hfb⟩ := OAI.CrouzeixHilbert.Conformal.riemann_mapping_bounded ho hb hs ha
  have hfd := hf.holomorphic
  obtain ⟨e,he,hes,het,hdi,hen⟩ := exists_biholomorphic_inverse ho
    hs.isPathConnected.isConnected.isPreconnected hfd hfb ha
    hda
  refine ⟨e.symm,het,hes,hdi,?_,?_,?_⟩
  · simpa only [e.symm_symm,he] using hfd
  · intro z hz
    have hzt : z ∈ e.target := het.symm ▸ hz
    have hw : e.symm z ∈ U := hes ▸ e.map_target hzt
    have hd : HasDerivAt e (deriv f (e.symm z)) (e.symm z) := by
      rw [he]
      exact ((hfd _ hw).differentiableAt (ho.mem_nhds hw)).hasDerivAt
    have hd' := e.hasDerivAt_symm hzt (hen _ hw) hd
    rw [hd'.deriv]
    exact inv_ne_zero (hen _ hw)
  · simpa only [e.symm_symm,he] using hen


theorem original_disk_biholomorphism (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (hs : IsSimplyConnected D.region) :
    ∃ Φ : OpenPartialHomeomorph ℂ ℂ,
      Φ.source=ball 0 1 ∧ Φ.target=(Perron.domain D hg).region ∧
      DifferentiableOn ℂ Φ (ball 0 1) ∧
      DifferentiableOn ℂ Φ.symm (Perron.domain D hg).region ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv Φ z ≠ 0) ∧
      (∀ w ∈ (Perron.domain D hg).region, deriv Φ.symm w ≠ 0) := by
  let J := RadialPower.ProjectedLinear.complexPlaneIsometry
  have hc : IsSimplyConnected (Perron.domain D hg).region :=
    J.toHomeomorph.isSimplyConnected_preimage.mpr hs
  have hn : (Perron.domain D hg).region.Nonempty := by
    obtain ⟨x,hx⟩ := D.nonempty
    refine ⟨J.symm x,?_⟩
    change J (J.symm x) ∈ D.region
    simpa only [J.apply_symm_apply] using hx
  exact exists_disk_biholomorphism (Perron.domain D hg).isOpen hc hn
    ((Perron.domain D hg).compact.isBounded.subset subset_closure)

end PlanarArxiv.Conformal
