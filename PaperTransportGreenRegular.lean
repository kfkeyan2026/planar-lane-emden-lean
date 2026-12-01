import PaperClosureGreenKernel
import PaperPerronDiagonal
import RobinMinimumActualTransport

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

theorem regularValue_closure_continuousAt (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (x : closure D.region) {y : PlanarPDE.Plane} (hy : y ∈ D.region)
    :
    ContinuousAt (fun z : closure D.region × PlanarPDE.Plane => Perron.regularValue D hg z.1 z.2) (x,y) := by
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
  exact hreg'.neg.div_const _

/-- With the source point in a fixed compact interior set, the actual
regular part is bounded uniformly up to the original C2 boundary. -/
theorem regularValue_compact_pole_bound (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {L : Set PlanarPDE.Plane} (hL : IsCompact L) (hLD : L ⊆ D.region) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closure D.region, ∀ y ∈ L,
      |Perron.regularValue D hg x y| ≤ C := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let F : closure D.region × L → ℝ := fun z => Perron.regularValue D hg z.1 z.2
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (regularValue_closure_continuousAt D hg z.1 (hLD z.2.property)).comp
      (f := fun w : closure D.region × L => (w.1,(w.2 : PlanarPDE.Plane)))
      (by fun_prop)
  let f : C(closure D.region × L,ℝ) := ⟨F,hF⟩
  refine ⟨‖f‖+1,by positivity,?_⟩
  intro x hx y hy
  have hb := ContinuousMap.norm_coe_le_norm f (⟨x,hx⟩,⟨y,hy⟩)
  change ‖Perron.regularValue D hg x y‖ ≤ ‖f‖ at hb
  have hb' : |Perron.regularValue D hg x y| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using hb
  exact hb'.trans (by linarith)

/-- A compactly supported interior transport is literally the identity in
a neighborhood of each original boundary point. -/
theorem areaTransport_fixed_near_boundary (D : PlanarPDE.Domain)
    {a b : PlanarPDE.Plane} (T : RobinMinimum.AreaTransport D.region a b)
    {x : PlanarPDE.Plane} (hx : x ∈ frontier D.region) :
    ∀ᶠ y in 𝓝 x, T.map y=y := by
  have hn : x ∉ T.supportSet := by
    intro hs
    apply hx.2
    rw [D.isOpen.interior_eq]
    exact T.supportSet_subset hs
  filter_upwards [T.compact_supportSet.isClosed.isOpen_compl.mem_nhds hn] with y hy
  exact T.fixed_outside y hy

/-- The R56 construction supplies every actual transport property needed
by the proof from the original open connected domain, without any boundary
smoothness premise or an assumed flow. Its local building blocks are
explicit smooth area-preserving shear commutators. -/
theorem exists_original_area_transport (D : PlanarPDE.Domain)
    (hconn : IsPreconnected D.region) {a b : PlanarPDE.Plane}
    (ha : a ∈ D.region) (hb : b ∈ D.region) :
    ∃ T : RobinMinimum.AreaTransport D.region a b,
      T.map a=b ∧ ∀ x ∈ frontier D.region, ∀ᶠ y in 𝓝 x, T.map y=y := by
  obtain ⟨T⟩ := RobinMinimum.exists_actual_area_transport D.isOpen hconn ha hb
  refine ⟨T,?_,fun x hx => areaTransport_fixed_near_boundary D T hx⟩
  simpa only [add_sub_cancel] using T.local_translation a (Metric.mem_ball_self T.radius_pos)

end PlanarArxiv.Concentration
