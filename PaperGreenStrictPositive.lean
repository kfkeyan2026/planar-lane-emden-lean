import PaperTransportGreenRegular
import PaperInteriorGreenHarmonic
import DiskAllPositiveStrongMinimum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric PlanarPDE
open PlanarPDE.NormalizedBoundary
open scoped Topology
namespace PlanarArxiv.Perron
local notation "E" => PlanarPDE.Plane

theorem green_nonnegative_off_diagonal (D : Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {x a : E} (hx : x∈D.region) (ha : a∈D.region) (hne : x≠a) :
    0 ≤ green D hg x a := by
  simpa only [GreenOperator.K,Set.indicator_of_mem
    (show (x,a)∈GreenOperator.offDiagonal D from ⟨hx,ha,hne⟩)] using
    (GreenOperator.kernel_bounds D hg hx ha).1

/-- One uniform punctured diagonal neighbourhood for all poles in an
interior compact set, derived from the actual regular part. -/
theorem green_near_compact_diagonal_lower (D : Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {K : Set E} (hK : IsCompact K) (hKD : K⊆D.region) :
    ∃r>0, ∀x∈closure D.region,∀a∈K,x≠a → ‖x-a‖<r →
      1 ≤ green D hg x a := by
  obtain ⟨C,_hC,hbound⟩ := Concentration.regularValue_compact_pole_bound D hg hK hKD
  refine ⟨Real.exp (-2*Real.pi*(C+1)),Real.exp_pos _,?_⟩
  intro x hx a ha hne hr
  have hn : 0<‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hl : Real.log ‖x-a‖ ≤ -2*Real.pi*(C+1) := by
    have hh := Real.log_le_log hn hr.le
    rwa [Real.log_exp] at hh
  have hH : regularValue D hg x a ≤ C := (le_abs_self _).trans (hbound x hx a ha)
  rw [green_eq_fundamental_sub_regularValue]
  have hdiv : C+1 ≤ -Real.log ‖x-a‖/(2*Real.pi) := by
    apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).mpr
    nlinarith only [hl]
  linarith

/-- Strict positivity of the actual Dirichlet Green kernel on a connected
original C2 domain. The pole is handled by its proved logarithmic lower
bound, so no punctured-domain connectivity premise is required. -/
theorem green_strict_positive (D : Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {a x : E}
    (ha : a∈D.region) (hx : x∈D.region) (hne : x≠a) :
    0<green D hg x a := by
  let U : Set E := {y | y∈D.region ∧ (y=a ∨ 0<green D hg y a)}
  let V : Set E := {y | y∈D.region ∧ y≠a ∧ green D hg y a=0}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    by_cases hya : y=a
    · subst y
      obtain ⟨r,hr,hlower⟩ := green_near_compact_diagonal_lower D hg
        (isCompact_singleton (x:=a)) (singleton_subset_iff.mpr ha)
      apply Filter.mem_of_superset (inter_mem (D.isOpen.mem_nhds ha) (ball_mem_nhds a hr))
      intro z hz
      refine ⟨hz.1,?_⟩
      by_cases hza : z=a
      · exact Or.inl hza
      · exact Or.inr (lt_of_lt_of_le (by norm_num)
          (hlower z (subset_closure hz.1) a (mem_singleton a) hza
            (by simpa only [mem_ball,dist_eq_norm] using hz.2)))
    · have hypos := hy.2.resolve_left hya
      have hc := (green_harmonic_field D hg hy.1 ha hya).1.continuousAt
      exact Filter.mem_of_superset
        (inter_mem (D.isOpen.mem_nhds hy.1) (hc (lt_mem_nhds hypos)))
        (fun z hz=>⟨hz.1,Or.inr hz.2⟩)
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hO : IsOpen (D.region\{a}) := D.isOpen.sdiff isClosed_singleton
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hO y ⟨hy.1,hy.2.1⟩
    have hzero : ∀z∈ball y r,green D hg z a=0 :=
      DiskAllPositive.superharmonic_zero_rigidity isOpen_ball
        (convex_ball y r).isPreconnected
        (fun z hz=>(green_harmonic_field D hg (hball hz).1 ha
          (hball hz).2).1.contDiffWithinAt)
        (fun z hz=>green_nonnegative_off_diagonal D hg (hball hz).1 ha (hball hz).2)
        (fun z hz=>le_of_eq (green_harmonic_field D hg (hball hz).1 ha (hball hz).2).2)
        (mem_ball_self hr) hy.2.2
    exact Filter.mem_of_superset (ball_mem_nhds y hr)
      (fun z hz=>⟨(hball hz).1,(hball hz).2,hzero z hz⟩)
  have hdis : Disjoint U V := Set.disjoint_left.mpr (by
    intro y hy hz
    rcases hy.2 with he | hp
    · exact hz.2.1 he
    · exact (ne_of_gt hp) hz.2.2)
  have hcover : D.region⊆U∪V := by
    intro y hy
    by_cases hya : y=a
    · exact Or.inl ⟨hy,Or.inl hya⟩
    · rcases (green_nonnegative_off_diagonal D hg hy ha hya).eq_or_lt with hz | hp
      · exact Or.inr ⟨hy,hya,hz.symm⟩
      · exact Or.inl ⟨hy,Or.inr hp⟩
  have hsub := hconn.subset_left_of_subset_union hU hV hdis hcover
    (show (D.region∩U).Nonempty from ⟨a,ha,ha,Or.inl rfl⟩)
  exact (hsub hx).2.resolve_left hne

end PlanarArxiv.Perron
