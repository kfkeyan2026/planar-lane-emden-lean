import ProjectionClassicalSameJet
import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Continuous local representatives of the same a.e. function agree at all
points in their common closed-domain patch, including boundary points. -/
theorem continuous_representatives_eqOn_overlap
    {Ω U W : Set V} (hΩ : IsOpen Ω) (hU : IsOpen U) (hW : IsOpen W)
    {f u v : V → ℝ} (hu : Continuous u) (hv : Continuous v)
    (huf : u =ᵐ[volume.restrict (Ω ∩ U)] f)
    (hvf : v =ᵐ[volume.restrict (Ω ∩ W)] f) :
    EqOn u v (closure Ω ∩ U ∩ W) := by
  have ha : u =ᵐ[volume.restrict ((U ∩ W) ∩ Ω)] v := by
    have h1 : u =ᵐ[volume.restrict ((U ∩ W) ∩ Ω)] f := ae_restrict_of_ae_restrict_of_subset
      (show (U ∩ W) ∩ Ω ⊆ Ω ∩ U from fun _ h => ⟨h.2,h.1.1⟩) huf
    have h2 : v =ᵐ[volume.restrict ((U ∩ W) ∩ Ω)] f := ae_restrict_of_ae_restrict_of_subset
      (show (U ∩ W) ∩ Ω ⊆ Ω ∩ W from fun _ h => ⟨h.2,h.1.2⟩) hvf
    exact h1.trans h2.symm
  have he := Measure.eqOn_open_of_ae_eq ha ((hU.inter hW).inter hΩ)
    hu.continuousOn hv.continuousOn
  intro x hx
  exact he.closure hu hv ((hU.inter hW).inter_closure ⟨⟨hx.1.2,hx.2⟩,hx.1.1⟩)

/-- Gluing actual a.e. representatives along an open cover preserves their
pointwise values and their true within-jets. Compatibility is proved from a.e.
equality, not assumed as extra transition data. -/
theorem exists_same_jet_gluing_of_ae_patch_representatives
    {ι : Type*} [Countable ι] {Ω : Set V} (hΩ : IsOpen Ω)
    (U : ι → Set V) (hU : ∀ i, IsOpen (U i))
    (hcover : closure Ω ⊆ ⋃ i, U i) {f : V → ℝ} (v : ι → V → ℝ)
    (hv : ∀ i, Continuous (v i))
    (hae : ∀ i, v i =ᵐ[volume.restrict (Ω ∩ U i)] f)
    {n : ℕ∞ω} (hcn : ∀ i, ContDiffOn ℝ n (v i) (closure Ω ∩ U i)) :
    ∃ g : V → ℝ, ContDiffOn ℝ n g (closure Ω) ∧
      g =ᵐ[volume.restrict Ω] f ∧
      (∀ i, EqOn g (v i) (closure Ω ∩ U i)) ∧
      (∀ i x, x ∈ closure Ω ∩ U i →
        g =ᶠ[𝓝[closure Ω] x] v i) ∧
      (∀ i x, x ∈ closure Ω ∩ U i → ∀ k : ℕ,
        iteratedFDerivWithin ℝ k g (closure Ω) x =
          iteratedFDerivWithin ℝ k (v i) (closure Ω) x) := by
  classical
  let g : V → ℝ := fun x => if hx : ∃ i, x ∈ U i then v hx.choose x else 0
  have he (i : ι) : EqOn g (v i) (closure Ω ∩ U i) := by
    intro x hx
    have hx' : ∃ j, x ∈ U j := ⟨i,hx.2⟩
    dsimp only [g]
    rw [dif_pos hx']
    exact continuous_representatives_eqOn_overlap hΩ (hU hx'.choose) (hU i)
      (hv hx'.choose) (hv i) (hae hx'.choose) (hae i)
      ⟨⟨hx.1,hx'.choose_spec⟩,hx.2⟩
  have hgerm (i : ι) (x : V) (hx : x ∈ closure Ω ∩ U i) :
      g =ᶠ[𝓝[closure Ω] x] v i := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hU i).mem_nhds hx.2)] with y hy hiy
    exact he i ⟨hy,hiy⟩
  refine ⟨g,?_,?_,he,hgerm,?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
    exact ⟨U i,hU i,hi,(hcn i).congr (he i)⟩
  · have ha : ∀ᵐ x ∂volume, ∀ i, x ∈ Ω ∩ U i → v i x = f x :=
      ae_all_iff.mpr (fun i => ae_imp_of_ae_restrict (hae i))
    filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem hΩ.measurableSet] with x hx hxo
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (subset_closure hxo))
    exact (he i ⟨subset_closure hxo,hi⟩).trans (hx i ⟨hxo,hi⟩)
  · intro i x hx k
    exact (hgerm i x hx).iteratedFDerivWithin_eq (he i hx) k

/-- Compactness extracts finitely many actual local representatives before
gluing them. The resulting global representative retains all true jets on
every selected patch. No chart-transition compatibility is assumed. -/
theorem exists_finite_same_jet_gluing
    {ι : Type*} {Ω : Set V} (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (U : ι → Set V) (hU : ∀ i, IsOpen (U i))
    (hcover : closure Ω ⊆ ⋃ i, U i) {f : V → ℝ} (v : ι → V → ℝ)
    (hv : ∀ i, Continuous (v i))
    (hae : ∀ i, v i =ᵐ[volume.restrict (Ω ∩ U i)] f)
    {n : ℕ∞ω} (hcn : ∀ i, ContDiffOn ℝ n (v i) (closure Ω ∩ U i)) :
    ∃ t : Finset ι, closure Ω ⊆ ⋃ i ∈ t, U i ∧
      ∃ g : V → ℝ, ContDiffOn ℝ n g (closure Ω) ∧
        g =ᵐ[volume.restrict Ω] f ∧
        (∀ i ∈ t, EqOn g (v i) (closure Ω ∩ U i)) ∧
        (∀ i ∈ t, ∀ x ∈ closure Ω ∩ U i, ∀ k : ℕ,
          iteratedFDerivWithin ℝ k g (closure Ω) x =
            iteratedFDerivWithin ℝ k (v i) (closure Ω) x) := by
  classical
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U hU hcover
  have hcov : closure Ω ⊆ ⋃ i : {i // i ∈ t}, U i.val := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hit,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hxi⟩
  obtain ⟨g,hg,hga,he,_,hj⟩ := exists_same_jet_gluing_of_ae_patch_representatives
    hΩ (fun i : {i // i ∈ t} => U i.val) (fun i => hU i.val) hcov
      (fun i => v i.val) (fun i => hv i.val) (fun i => hae i.val) (fun i => hcn i.val)
  exact ⟨t,ht,g,hg,hga,fun i hi => he ⟨i,hi⟩,fun i hi => hj ⟨i,hi⟩⟩

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
