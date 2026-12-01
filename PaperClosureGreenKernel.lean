import PaperInteriorGreenKernels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open PDELibNextR8.HarmonicCenter PDELibNextR7.MovingProjection
open scoped Topology
namespace PlanarArxiv.Concentration
private abbrev J := complexPlaneIsometry

local instance (A : PDELibNextR7.MovingProjection.Domain) :
    NormedAddCommGroup C(closure A.region,ℝ) := inferInstance
local instance (A : PDELibNextR7.MovingProjection.Domain) :
    NormedSpace ℝ C(closure A.region,ℝ) := inferInstance

theorem regularFamily_continuousAt (A : PDELibNextR7.MovingProjection.Domain)
    {y : ℂ} (hy : y ∈ A.region) : ContinuousAt (regularFunction A) y := by
  obtain ⟨d,hd,hsep⟩ := PDELibNextR9.HarmonicCenterC1.exists_separated_of_mem hy
  exact (regularFunction_hasFDerivAt hd hsep).continuousAt

/-- The field variable may reach the original boundary; the pole remains
in the interior and separated from the field point. -/
theorem green_closure_continuousAt (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (x : closure D.region) {y : PlanarPDE.Plane} (hy : y ∈ D.region)
    (hne : (x : PlanarPDE.Plane) ≠ y) :
    ContinuousAt (fun z : closure D.region × PlanarPDE.Plane => Perron.green D hg z.1 z.2) (x,y) := by
  let A := Perron.domain D hg
  have hyA : J.symm y ∈ A.region := by
    change J (J.symm y) ∈ D.region
    rwa [J.apply_symm_apply]
  have hxA (z : closure D.region) : J.symm (z : PlanarPDE.Plane) ∈ closure A.region := by
    change J.symm (z : PlanarPDE.Plane) ∈ closure (J.toHomeomorph ⁻¹' D.region)
    rw [←J.toHomeomorph.preimage_closure]
    change J (J.symm (z : PlanarPDE.Plane)) ∈ closure D.region
    simpa only [J.apply_symm_apply] using z.property
  let X : closure D.region × PlanarPDE.Plane → closure A.region :=
    fun z => ⟨J.symm z.1,hxA z.1⟩
  have hX : Continuous X :=
    (J.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hY : Continuous (fun z : closure D.region × PlanarPDE.Plane => J.symm z.2) :=
    J.symm.continuous.comp continuous_snd
  have hFc : ContinuousAt (regularFunction A) (J.symm y) :=
    regularFamily_continuousAt A hyA
  have hYat : ContinuousAt (fun z : closure D.region × PlanarPDE.Plane => J.symm z.2) (x,y) :=
    hY.continuousAt
  have hF : ContinuousAt (fun z : closure D.region × PlanarPDE.Plane =>
      regularFunction A (J.symm z.2)) (x,y) := by
    set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      exact ContinuousAt.comp (f := fun z : closure D.region × PlanarPDE.Plane => J.symm z.2)
        (g := regularFunction A) (x := (x,y)) hFc hYat
  have hreg : ContinuousAt (fun z : closure D.region × PlanarPDE.Plane =>
      regularFunction A (J.symm z.2) (X z)) (x,y) :=
    (continuous_eval : Continuous (fun z : C(closure A.region,ℝ) × closure A.region => z.1 z.2)).continuousAt.comp
      (hF.prodMk hX.continuousAt)
  have heq : (fun z : closure D.region × PlanarPDE.Plane => regularFunction A (J.symm z.2) (X z))
      =ᶠ[𝓝 (x,y)] (fun z => regularLift A (J.symm z.2) (J.symm z.1)) := by
    have hnear : ∀ᶠ z : closure D.region × PlanarPDE.Plane in 𝓝 (x,y), J.symm z.2 ∈ A.region :=
      hY.continuousAt (A.isOpen.mem_nhds hyA)
    filter_upwards [hnear] with z hz
    obtain ⟨d,hd,hsep⟩ := PDELibNextR9.HarmonicCenterC1.exists_separated_of_mem hz
    exact regularFunction_apply hd hsep (X z)
  have hreg' := hreg.congr_of_eventuallyEq heq.symm
  have hdiff : ContinuousAt (fun z : closure D.region × PlanarPDE.Plane => J.symm z.1-J.symm z.2) (x,y) :=
    ((J.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).sub hY).continuousAt
  have hn : ‖J.symm (x : PlanarPDE.Plane)-J.symm y‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hne (J.symm.injective h)))
  exact ((hdiff.norm.log hn).neg.div_const _).sub (hreg'.neg.div_const _)

theorem closure_cutoff_green_continuous (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set PlanarPDE.Plane} (hS : S ⊆ closure D.region)
    (χ : PlanarPDE.Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ)) :
    Continuous (fun z : S × closure D.region => χ z.2*Perron.green D hg z.1 z.2) := by
  let X : S × closure D.region → closure D.region := fun z => ⟨z.1,hS z.1.property⟩
  let Y : S × closure D.region → PlanarPDE.Plane := fun z => z.2
  have hX : Continuous X := (continuous_subtype_val.comp continuous_fst).subtype_mk _
  have hY : Continuous Y := continuous_subtype_val.comp continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : Y z ∈ tsupport χ
  · have hne : (X z : PlanarPDE.Plane) ≠ Y z := by
      intro he
      exact Set.disjoint_left.mp hsep z.1.property (he.symm ▸ hz)
    have hG := green_closure_continuousAt D hg (X z) (hs hz) hne
    have hcomp : ContinuousAt (fun w : S × closure D.region => Perron.green D hg (X w) (Y w)) z :=
      ContinuousAt.comp (f := fun w => (X w,Y w)) hG (hX.prodMk hY).continuousAt
    exact (hχ.comp hY).continuousAt.mul hcomp
  · have hnear : ∀ᶠ w in 𝓝 z, Y w ∉ tsupport χ :=
      ((isClosed_tsupport χ).isOpen_compl.preimage hY).mem_nhds hz
    have heq : (fun w : S × closure D.region => χ (Y w)*Perron.green D hg (X w) (Y w))
        =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
      filter_upwards [hnear] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw,zero_mul]
    have hval : χ (Y z)*Perron.green D hg (X z) (Y z)=0 := by
      rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
    change Tendsto (fun w => χ (Y w)*Perron.green D hg (X w) (Y w)) (𝓝 z)
      (𝓝 (χ (Y z)*Perron.green D hg (X z) (Y z)))
    rw [hval]
    exact tendsto_const_nhds.congr' heq.symm

/-- Uniform value convergence also holds on compact sets touching the boundary.
This theorem makes no assertion about boundary derivatives. -/
theorem closure_cutoff_green_weak_uniform (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set PlanarPDE.Plane} (hSc : IsCompact S) (hS : S ⊆ closure D.region)
    (χ : PlanarPDE.Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ))
    {μn : ℕ → FiniteMeasure (closure D.region)} {μ : FiniteMeasure (closure D.region)}
    (hw : Tendsto μn atTop (𝓝 μ)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      |(∫ y : closure D.region, χ y*Perron.green D hg x y ∂(μn n : Measure (closure D.region)))-
        (∫ y : closure D.region, χ y*Perron.green D hg x y ∂(μ : Measure (closure D.region)))| < ε := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  intro ε hε
  have h := finite_weak_kernel_uniform hw _ (closure_cutoff_green_continuous D hg hS χ hχ hs hsep) ε hε
  filter_upwards [h] with n hn x hx
  exact hn ⟨x,hx⟩

end PlanarArxiv.Concentration
