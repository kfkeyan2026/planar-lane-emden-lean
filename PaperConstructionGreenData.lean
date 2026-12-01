import PaperConstructionGreenLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open PlanarPDE.NormalizedBoundary
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original R56 off-domain convention is retained. Every interior
pole uses the actual Perron regular part on the original C2 domain. -/
def regularPartJoint {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (z : E×E) : ℝ := by
  classical
  exact if hξ : z.2∈Ω then greenRegularPart ho hb hg z.2 hξ z.1 else 0

def canonicalRobin {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ξ : E) : ℝ :=
  regularPartJoint ho hb hg (ξ,ξ)

def canonicalGreen {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (z : E×E) : ℝ :=
  -Real.log ‖z.1-z.2‖/(2*Real.pi)-regularPartJoint ho hb hg z

theorem regularPartJoint_eq_greenRegularPart {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ξ : E} (hξ : ξ∈Ω) (x : E) :
    regularPartJoint ho hb hg (x,ξ)=greenRegularPart ho hb hg ξ hξ x := by
  simp [regularPartJoint,hξ]

theorem regularPartJoint_eq_map {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ξ : E} (hξ : ξ∈Ω) (x : closure Ω) :
    regularPartJoint ho hb hg (x,ξ)=regularPartMap ho hb hg ξ x := by
  rw [regularPartJoint_eq_greenRegularPart ho hb hg hξ,regularPartMap_apply ho hb hg hξ]

theorem regularPartJoint_eq_actual (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {ξ : E} (hξ : ξ∈D.region) (x : E) :
    regularPartJoint D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,ξ)=
      Perron.regularValue D hg x ξ := by
  rw [regularPartJoint_eq_greenRegularPart _ _ _ hξ]
  rfl

theorem canonicalGreen_eq_actual (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {ξ : E} (hξ : ξ∈D.region) (x : E) :
    canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,ξ)=
      Perron.green D hg x ξ := by
  rw [canonicalGreen,regularPartJoint_eq_actual D hg hξ,
    Perron.green_eq_fundamental_sub_regularValue]

theorem canonicalRobin_eq_actual (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {ξ : E} (hξ : ξ∈D.region) :
    canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg ξ=
      Perron.robinValue D hg ξ := by
  exact regularPartJoint_eq_actual D hg hξ ξ

theorem regularPartJoint_contDiffOn {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ContDiffOn ℝ 2 (regularPartJoint ho hb hg) (Ω ×ˢ Ω) := by
  by_cases hne : Ω.Nonempty
  · let D : PlanarPDE.Domain := ⟨Ω,ho,hb.isCompact_closure,hne⟩
    apply (Perron.regularValue_joint_C2 D hg).congr
    intro z hz
    exact regularPartJoint_eq_actual D hg hz.2 z.1
  · intro z hz
    exact (hne ⟨z.1,hz.1⟩).elim

theorem canonicalRobin_contDiffOn {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ContDiffOn ℝ 2 (canonicalRobin ho hb hg) Ω :=
  (regularPartJoint_contDiffOn ho hb hg).comp (f:=fun x : E=>(x,x))
    (contDiffOn_id.prodMk contDiffOn_id) (fun _ hx=>⟨hx,hx⟩)

theorem canonicalGreen_contDiffAt {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {x ξ : E} (hx : x∈Ω) (hξ : ξ∈Ω) (hne : x≠ξ) :
    ContDiffAt ℝ 2 (canonicalGreen ho hb hg) (x,ξ) := by
  have hreg := ((regularPartJoint_contDiffOn ho hb hg) (x,ξ) ⟨hx,hξ⟩).contDiffAt
    ((ho.prod ho).mem_nhds ⟨hx,hξ⟩)
  have hnorm := (contDiffAt_norm ℝ (sub_ne_zero.mpr hne)).comp (x,ξ)
    (contDiffAt_fst.sub contDiffAt_snd : ContDiffAt ℝ 2 (fun z : E×E=>z.1-z.2) (x,ξ))
  exact ((hnorm.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).neg.div_const _).sub hreg

end PlanarArxiv.Construction
