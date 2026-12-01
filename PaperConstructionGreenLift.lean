import PaperConstructionLogDerivative
import PaperPerronPoleExpansion
import MatchingGreenLocalLogLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open RadialPower.MatchingGreen
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)
private abbrev J := complexPlaneIsometry

/-- The construction regular part is the actual previously verified
Perron regular part; the interior pole supplies nonemptiness of the domain. -/
def greenRegularPart {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ξ : E) (hξ : ξ∈Ω) : E→ℝ :=
  fun x=>Perron.regularValue ⟨Ω,ho,hb.isCompact_closure,⟨ξ,hξ⟩⟩ hg x ξ

theorem greenRegularPart_spec {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ξ : E) (hξ : ξ∈Ω) :
    ContinuousOn (greenRegularPart ho hb hg ξ hξ) (closure Ω) ∧
      HarmonicOnNhd (greenRegularPart ho hb hg ξ hξ) Ω ∧
      EqOn (greenRegularPart ho hb hg ξ hξ)
        (fun x=>Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) := by
  let D : PlanarPDE.Domain := ⟨Ω,ho,hb.isCompact_closure,⟨ξ,hξ⟩⟩
  let A := Perron.domain D hg
  have hm : J.symm ξ∈A.region := by
    change J (J.symm ξ)∈Ω
    rwa [J.apply_symm_apply]
  have hH := PDELibNextR25.PlanarGreenRobin.regularPart_harmonic hm
  refine ⟨hH.2.comp J.symm.continuous.continuousOn ?_,?_,?_⟩
  · intro x hx
    change J.symm x∈closure (J.toHomeomorph ⁻¹' Ω)
    rw [←J.toHomeomorph.preimage_closure]
    change J (J.symm x)∈closure Ω
    simpa only [J.apply_symm_apply] using hx
  · intro x hx
    have hh := Perron.regularValue_harmonic_field D hg hx hξ
    refine ⟨hh.1,?_⟩
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (Perron.regularValue_harmonic_field D hg hy hξ).2
  · intro x hx
    have hxA : J.symm x∈frontier A.region := by
      change J.symm x∈frontier (J.toHomeomorph ⁻¹' Ω)
      rw [←J.toHomeomorph.preimage_frontier]
      change J (J.symm x)∈frontier Ω
      simpa only [J.apply_symm_apply] using hx
    change PDELibNextR25.PlanarGreenRobin.regularPart A (J.symm ξ) (J.symm x)=_
    rw [PDELibNextR25.PlanarGreenRobin.regularPart_boundary hm hxA,
      PDELibNextR25.PlanarGreenRobin.fundamental,←J.symm.map_sub,J.symm.norm_map]
    dsimp only
    rw [one_div,Real.log_inv]

theorem lifting_eq_greenRegularPart {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (f : RadialPower.MatchingGreen.liftingData) {ξ : E} (hξ : ξ∈Ω)
    (hboundary : EqOn (f : E→ℝ) (fun x=>Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω)) :
    EqOn (harmonicLift ho hb hg f) (greenRegularPart ho hb hg ξ hξ) (closure Ω) := by
  obtain ⟨hc,hh,hbnd⟩ := greenRegularPart_spec ho hb hg ξ hξ
  exact harmonicLift_unique ho hb hg
    (show ContDiff ℝ 4 (f : E→ℝ) from f.property).continuous.continuousOn hc hh
    (fun x hx=>(hbnd hx).trans (hboundary hx).symm)

theorem localLogLifting_eq_greenRegularPart {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ξ₀ : E} {d : ℝ} (hd : 0<d) (hball : ball ξ₀ d⊆Ω)
    {ξ : E} (hξ : ξ∈ball ξ₀ (d/8)) :
    let f : RadialPower.MatchingGreen.liftingData :=
      ⟨fun x=>localLogLifting ξ₀ d hd (ξ,x),localLogLifting_slice_contDiff ξ₀ hd hξ 4⟩
    ∀hξΩ : ξ∈Ω,EqOn (harmonicLift ho hb hg f) (greenRegularPart ho hb hg ξ hξΩ) (closure Ω) := by
  intro f hξΩ
  exact lifting_eq_greenRegularPart ho hb hg f hξΩ (localLogLifting_boundary ho hd hball ξ)

def regularPartMap {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ξ : E) : C(closure Ω,ℝ) := by
  classical
  exact if hξ : ξ∈Ω then ⟨fun x=>greenRegularPart ho hb hg ξ hξ x,
    (greenRegularPart_spec ho hb hg ξ hξ).1.domRestrict⟩ else 0

theorem regularPartMap_apply {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) {ξ : E} (hξ : ξ∈Ω) (x : closure Ω) :
    regularPartMap ho hb hg ξ x=greenRegularPart ho hb hg ξ hξ x := by
  simp [regularPartMap,hξ]

theorem regularPartMap_local_eq {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ξ₀ : E} {d : ℝ} (hd : 0<d) (hball : ball ξ₀ d⊆Ω)
    {ξ : E} (hξ : ξ∈ball ξ₀ (d/8)) :
    regularPartMap ho hb hg ξ=liftingMap ho hb hg (localLogDataFamily ξ₀ hd ξ) := by
  have hξΩ : ξ∈Ω := hball (ball_subset_ball (by linarith) hξ)
  have hdata : EqOn (localLogDataFamily ξ₀ hd ξ : E→ℝ)
      (fun x=>Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) := by
    intro x hx
    rw [localLogDataFamily_apply ξ₀ hd hξ]
    exact localLogLifting_boundary ho hd hball ξ hx
  have he := lifting_eq_greenRegularPart ho hb hg (localLogDataFamily ξ₀ hd ξ) hξΩ hdata
  ext x
  rw [regularPartMap_apply ho hb hg hξΩ]
  exact (he x.property).symm

theorem regularPartMap_differentiableOn {Ω : Set E} [CompactSpace (closure Ω)]
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    DifferentiableOn ℝ (regularPartMap ho hb hg) Ω := by
  intro ξ hξ
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp ho ξ hξ
  have hξ16 : ξ∈ball ξ (d/16) := mem_ball_self (by positivity)
  have hD := localLogHarmonic_hasFDerivAt ho hb hg ξ hd hξ16
  have he : regularPartMap ho hb hg =ᶠ[𝓝 ξ]
      (fun q=>liftingMap ho hb hg (localLogDataFamily ξ hd q)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0<d/8))] with q hq
    exact regularPartMap_local_eq ho hb hg hd hball hq
  exact (hD.congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt

end PlanarArxiv.Construction
