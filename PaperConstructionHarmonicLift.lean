import PaperPerron
import MatchingGreenLiftingOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)
private abbrev J := complexPlaneIsometry

/-- The original C2 geometry defines the actual Perron domain even when
the open set is empty. No higher boundary regularity is encoded here. -/
def regularDomain {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) : PDELibNextR7.MovingProjection.Domain where
  region := J ⁻¹' Ω
  isOpen := ho.preimage J.continuous
  compact := by
    change IsCompact (closure (J.toHomeomorph ⁻¹' Ω))
    rw [←J.toHomeomorph.preimage_closure]
    exact J.toHomeomorph.isCompact_preimage.mpr hb.isCompact_closure
  regular := by
    intro p hp
    obtain ⟨c,r,hr,hd,he⟩ := Perron.exterior_disks ho hg p hp
    obtain ⟨a,ha,hs,hstrict⟩ := PDELib.Elliptic.DomainPerron.strict_exterior_ball hr hd he
    exact ⟨_,PDELib.Elliptic.DomainPerron.exterior_disk_barrier (half_pos hr) hs ha
      (fun z hz hne=>hstrict z (frontier_subset_closure hz) hne)⟩

def harmonicLift {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (f : E→ℝ) : E→ℝ :=
  PDELibNextR7.MovingProjection.lift (regularDomain ho hb hg) (f ∘ J) ∘ J.symm

private theorem boundary_preimage {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    frontier (regularDomain ho hb hg).region=J ⁻¹' frontier Ω :=
  (J.toHomeomorph.preimage_frontier Ω).symm

private theorem closure_preimage {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    closure (regularDomain ho hb hg).region=J ⁻¹' closure Ω :=
  (J.toHomeomorph.preimage_closure Ω).symm

/-- Actual continuous boundary extension and genuine interior harmonicity,
before the separate C2,alpha Schauder upgrade. -/
theorem harmonicLift_spec {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {f : E→ℝ} (hf : ContinuousOn f (frontier Ω)) :
    ContinuousOn (harmonicLift ho hb hg f) (closure Ω) ∧
      HarmonicOnNhd (harmonicLift ho hb hg f) Ω ∧
      EqOn (harmonicLift ho hb hg f) f (frontier Ω) := by
  let A := regularDomain ho hb hg
  have hc : ContinuousOn (f ∘ J) (frontier A.region) :=
    hf.comp J.continuous.continuousOn (fun z hz=>by rw [boundary_preimage] at hz; exact hz)
  have hH := PDELibNextR7.MovingProjection.lift_spec A hc
  have hmem {x : E} (hx : x∈Ω) : J.symm x∈A.region := by
    change J (J.symm x)∈Ω
    rwa [J.apply_symm_apply]
  have hpoint {x : E} (hx : x∈Ω) :
      ContDiffAt ℝ 2 (harmonicLift ho hb hg f) x ∧
      Laplacian.laplacian (harmonicLift ho hb hg f) x=0 := by
    have hh := hH.1.1 _ (hmem hx)
    refine ⟨hh.1.comp x J.symm.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
    exact (J.symm.laplacian_comp _ x).trans hh.2.self_of_nhds
  refine ⟨hH.1.2.comp J.symm.continuous.continuousOn ?_,?_,?_⟩
  · intro x hx
    rw [closure_preimage]
    change J (J.symm x)∈closure Ω
    simpa only [J.apply_symm_apply] using hx
  · intro x hx
    refine ⟨(hpoint hx).1,?_⟩
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (hpoint hy).2
  · intro x hx
    have hm : J.symm x∈frontier A.region := by
      rw [boundary_preimage]
      change J (J.symm x)∈frontier Ω
      simpa only [J.apply_symm_apply] using hx
    simpa only [harmonicLift,A,Function.comp_apply,J.apply_symm_apply] using hH.2 hm

theorem harmonicLift_bounds {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {f : E→ℝ} (hf : ContinuousOn f (frontier Ω)) {m M : ℝ}
    (hbound : ∀x∈frontier Ω,m ≤ f x ∧ f x ≤ M) :
    ∀x∈closure Ω,m ≤ harmonicLift ho hb hg f x ∧ harmonicLift ho hb hg f x ≤ M := by
  have hc : ContinuousOn (f ∘ J) (frontier (regularDomain ho hb hg).region) :=
    hf.comp J.continuous.continuousOn (fun z hz=>by rw [boundary_preimage] at hz; exact hz)
  have hh := PDELibNextR7.MovingProjection.lift_bounds (regularDomain ho hb hg) hc
    (fun z hz=>hbound (J z) (by rw [boundary_preimage] at hz; exact hz))
  intro x hx
  apply hh
  rw [closure_preimage]
  change J (J.symm x)∈closure Ω
  simpa only [J.apply_symm_apply] using hx

theorem harmonicLift_unique {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {f H : E→ℝ} (hf : ContinuousOn f (frontier Ω))
    (hH : ContinuousOn H (closure Ω)) (hHH : HarmonicOnNhd H Ω)
    (hboundary : EqOn H f (frontier Ω)) : EqOn (harmonicLift ho hb hg f) H (closure Ω) := by
  obtain ⟨hc,hh,hbnd⟩ := harmonicLift_spec ho hb hg hf
  exact harmonic_unique_on_closure ho hb hc hH hh hHH
    (fun x hx=>(hbnd hx).trans (hboundary hx).symm)

/-- The R56 smooth boundary-data space is retained, while its actual
extension now uses only the original C2 domain and the Perron envelope. -/
private theorem liftingData_continuous (f : RadialPower.MatchingGreen.liftingData) :
    Continuous (f : E→ℝ) := (show ContDiff ℝ 4 (f : E→ℝ) from f.property).continuous

def liftingMap {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    RadialPower.MatchingGreen.liftingData →ₗ[ℝ] C(closure Ω,ℝ) where
  toFun f := ⟨fun x=>harmonicLift ho hb hg f x,
    (harmonicLift_spec ho hb hg (liftingData_continuous f).continuousOn).1.domRestrict⟩
  map_add' f g := by
    ext x
    obtain ⟨hf,hfH,hfb⟩ := harmonicLift_spec ho hb hg (liftingData_continuous f).continuousOn
    obtain ⟨hg',hgH,hgb⟩ := harmonicLift_spec ho hb hg (liftingData_continuous g).continuousOn
    exact harmonicLift_unique ho hb hg (liftingData_continuous (f+g)).continuousOn
      (hf.add hg') (fun y hy=>(hfH y hy).add (hgH y hy))
      (fun y hy=>by simp only [Pi.add_apply,Submodule.coe_add,hfb hy,hgb hy]) x.property
  map_smul' a f := by
    ext x
    obtain ⟨hf,hfH,hfb⟩ := harmonicLift_spec ho hb hg (liftingData_continuous f).continuousOn
    exact harmonicLift_unique ho hb hg (liftingData_continuous (a • f)).continuousOn
      (hf.const_smul a) (fun y hy=>(hfH y hy).const_smul)
      (fun y hy=>by simp only [Pi.smul_apply,Submodule.coe_smul,hfb hy]) x.property

end PlanarArxiv.Construction
