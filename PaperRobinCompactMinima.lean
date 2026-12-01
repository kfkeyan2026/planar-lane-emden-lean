import PaperRobinBoundaryBarrier
import PaperRobinMinimumAttained
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.Perron
open PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane
private abbrev J:=RadialPower.ProjectedLinear.complexPlaneIsometry

theorem robinValue_boundary_large (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a:Plane} (ha:a∈frontier D.region) (M:ℝ) :
    ∃r>0,∀z∈D.region,dist z a<r → M<robinValue D hg z := by
  obtain ⟨b,hab,hs⟩:=(hg a ha).strict_exterior_ball
  let t:=min (dist a b) (Real.exp (-2*Real.pi*(M+1))/6)
  have ht:0<t:=lt_min hab (by positivity)
  have htb:t≤dist a b:=min_le_left _ _
  have hall (x:Plane) (hx:x∈closure D.region):dist a b≤dist x b:=by
    rcases eq_or_ne x a with rfl|hne
    · rfl
    · exact (hs x hx hne).le
  obtain ⟨w,haw,hw⟩:=exterior_pole_at_depth ht htb hall
  refine ⟨t,ht,?_⟩
  intro z hz hza
  let A:=domain D hg
  have hz':J.symm z∈A.region:=by change J (J.symm z)∈D.region; rwa [J.apply_symm_apply]
  have hw' (x:ℂ) (hx:x∈closure A.region):t≤dist x (J.symm w):=by
    have hcl:closure A.region=J.toHomeomorph ⁻¹' closure D.region:=(J.toHomeomorph.preimage_closure _).symm
    rw [hcl] at hx
    have hm:J x∈closure D.region:=hx
    simpa only [←J.isometry.dist_eq x (J.symm w),J.apply_symm_apply] using hw (J x) hm
  have hzw:dist (J.symm z) (J.symm w)≤2*t:=by
    rw [J.symm.isometry.dist_eq]
    linarith [dist_triangle z a w]
  have hl:=robin_near_exterior_pole A hz' ht hw' hzw
  have hex:6*t≤Real.exp (-2*Real.pi*(M+1)):=by
    have h:=min_le_right (dist a b) (Real.exp (-2*Real.pi*(M+1))/6)
    change t≤_ at h
    linarith
  have hlog:=Real.log_le_log (show 0<6*t by positivity) hex
  rw [Real.log_exp] at hlog
  have hbase:M < -Real.log (6*t)/(2*Real.pi):=(lt_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_pos])
  exact hbase.trans_le hl

theorem robinValue_compact_sublevel (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (M:ℝ) : IsCompact {x∈D.region | robinValue D hg x≤M} := by
  let S: Set Plane:={x∈D.region | robinValue D hg x≤M}
  have hclosed:IsClosed S:=by
    rw [←isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    by_cases hin:x∈D.region
    · have hgt:M<robinValue D hg x:=lt_of_not_ge (fun h=>hx ⟨hin,h⟩)
      exact Filter.mem_of_superset ((robin_C1 D hg hin).continuousAt.eventually (lt_mem_nhds hgt))
        (fun _ hy hbad=>not_lt_of_ge hbad.2 hy)
    · by_cases hcl:x∈closure D.region
      · obtain ⟨r,hr,h⟩:=robinValue_boundary_large D hg (mem_frontier_of_not_mem D hcl hin) M
        apply Filter.mem_of_superset (ball_mem_nhds x hr)
        intro y hy hbad
        exact (not_lt_of_ge hbad.2) (h y hbad.1 (mem_ball.mp hy))
      · exact Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hcl)
          (fun _ hy hbad=>hy (subset_closure hbad.1))
  exact D.compact.of_isClosed_subset hclosed (fun _ hx=>subset_closure hx.1)

def robinMinima (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) : Set Plane :=
  {x∈D.region | IsLeast (robinValue D hg '' D.region) (robinValue D hg x)}

theorem robinMinima_compact_nonempty (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) : IsCompact (robinMinima D hg) ∧ (robinMinima D hg).Nonempty := by
  obtain ⟨a,ha,hmin⟩:=PlanarArxiv.Concentration.robin_minimum_attained D hg hconn
  refine ⟨?_,⟨a,ha,hmin⟩⟩
  have he:robinMinima D hg={x∈D.region | robinValue D hg x≤robinValue D hg a}:=by
    ext x
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,h.2 hmin.1⟩
    · rintro ⟨hx,h⟩
      exact ⟨hx,mem_image_of_mem _ hx,fun _ hy=>h.trans (hmin.2 hy)⟩
  rw [he]
  exact robinValue_compact_sublevel D hg _

/-- Nondegeneracy at the global minima implies finiteness. The compact
set and its interior separation come from the original Perron kernel. -/
theorem finite_nondegenerate_robin_minima (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    (hnd:∀x∈robinMinima D hg,∃L:Plane≃L[ℝ]Plane,HasFDerivAt
      (gradient (Construction.canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg))
      L.toContinuousLinearMap x) :
    (robinMinima D hg).Finite ∧ (robinMinima D hg).Nonempty := by
  obtain ⟨hc,hne⟩:=robinMinima_compact_nonempty D hg hconn
  let R:=Construction.canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg
  have hzero (x:Plane) (hx:x∈robinMinima D hg):gradient R x=0:=by
    have hmin:IsLocalMin R x:=by
      filter_upwards [D.isOpen.mem_nhds hx.1] with y hy
      change R x≤R y
      dsimp only [R]
      rw [Construction.canonicalRobin_eq_actual D hg hx.1,Construction.canonicalRobin_eq_actual D hg hy]
      exact hx.2.2 (mem_image_of_mem _ hy)
    simp only [gradient,hmin.fderiv_eq_zero,map_zero]
  refine ⟨hc.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_),hne⟩
  intro a ha
  obtain ⟨L,hD⟩:=hnd a ha
  have hR:ContDiffAt ℝ 2 R a:=((Construction.canonicalRobin_contDiffOn D.isOpen _ hg)
    a ha.1).contDiffAt (D.isOpen.mem_nhds ha.1)
  have hgrad:ContDiffAt ℝ 1 (gradient R) a:=
    (InnerProductSpace.toDual ℝ Plane).symm.contDiff.contDiffAt.comp a (hR.fderiv_right (by norm_num))
  have hs:HasStrictFDerivAt (gradient R) L.toContinuousLinearMap a:=hgrad.hasStrictFDerivAt' hD (by norm_num)
  let e:=hs.toOpenPartialHomeomorph (gradient R)
  have hae:a∈e.source:=hs.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source,e.open_source,?_⟩
  ext y
  constructor
  · rintro ⟨he,hm⟩
    exact e.injOn he hae ((hzero y hm).trans (hzero a ha).symm)
  · rintro rfl
    exact ⟨hae,ha⟩

end PlanarArxiv.Perron
