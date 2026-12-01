import DiskAllPositiveStrictComparison
import NormalizedBoundaryWeightedCore
import NormalizedBoundaryCapMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal

namespace PlanarPDE.DiskAllPositive
open NormalizedBoundary

variable {p q : ℝ} (S : Solution unitDisk p q)
    (hu : Continuous S.u) (hv : Continuous S.v)

include hu hv

theorem reflected_order_isClosed (e : Plane) : IsClosed {s : ℝ | ReflectedOrder S e s} := by
  have hc (x : Plane) : Continuous (fun s : ℝ => planeReflection e s x) :=
    (planeReflection_joint_continuous e).comp (continuous_id.prodMk continuous_const)
  have hclosed (x : Plane) : IsClosed {s : ℝ | s ≤ ⟪e,x⟫_ℝ ∨
      S.u x ≤ S.u (planeReflection e s x) ∧ S.v x ≤ S.v (planeReflection e s x)} :=
    (isClosed_le continuous_id continuous_const).union
      ((isClosed_le continuous_const (hu.comp (hc x))).inter
        (isClosed_le continuous_const (hv.comp (hc x))))
  have hall := isClosed_iInter (fun x : Plane =>
    isClosed_iInter (fun _ : x ∈ unitDisk.region => hclosed x))
  convert hall using 1
  ext s
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro hs x hx
    by_cases h : ⟪e,x⟫_ℝ < s
    · exact Or.inr (hs x ⟨hx,h⟩)
    · exact Or.inl (le_of_not_gt h)
  · intro hs x hx
    exact (hs x hx.1).resolve_left (not_le_of_gt hx.2)

theorem reflected_order_closure {e : Plane} {s : ℝ} (hs : ReflectedOrder S e s) :
    ∀ x ∈ closure (reflectionCap unitDisk.region e s),
      S.u x ≤ S.u (planeReflection e s x) ∧ S.v x ≤ S.v (planeReflection e s x) := by
  exact closure_minimal hs ((isClosed_le hu
    (hu.comp (planeReflection_contDiff e s).continuous)).inter
      (isClosed_le hv (hv.comp (planeReflection_contDiff e s).continuous)))

/-- A genuine small-complement comparison budget for this fixed solution. -/
theorem reflected_small_complement_comparison
    (hp : 1 < p) (hq : 1 < q) {M : ℝ} (hM : 0 ≤ M)
    (hvalues : ∀ x ∈ unitDisk.region, S.u x ≤ M ∧ S.v x ≤ M)
    {e : Plane} (he : ‖e‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, s ≤ 0 →
      ∀ F : Set Plane, IsCompact F → volume.real (reflectionCap unitDisk.region e s \ F) ≤ δ →
        (∀ x ∈ F, S.u x ≤ S.u (planeReflection e s x) ∧
          S.v x ≤ S.v (planeReflection e s x)) → ReflectedOrder S e s := by
  let C := 1 * (p * M ^ (p-1) + q * M ^ (q-1))
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hb : Bornology.IsBounded unitDisk.region :=
    unitDisk.compact.isBounded.subset subset_closure
  obtain ⟨δ,hδ,hcmp⟩ := cooperative_small_measure_in_bounded_region hb hC
  refine ⟨δ,hδ,?_⟩
  intro s hs F hF hvol hcore
  have hreflect := disk_cap_reflects he hs
  have hcap := reflectionCap_isOpen unitDisk.isOpen e s
  have hprop : CooperativeMaximumProperty (reflectionCap unitDisk.region e s \ F) C :=
    hcmp _ (hcap.sdiff hF.isClosed) (fun x hx => hx.1.1) hvol
  have hout := weighted_lane_emden_comparison_off_compact_core hF.isClosed hp hq hM
    (show (0 : ℝ) ≤ 1 by norm_num) hprop hu.continuousOn
    (hu.comp (planeReflection_contDiff e s).continuous).continuousOn
    hv.continuousOn (hv.comp (planeReflection_contDiff e s).continuous).continuousOn
    (fun x hx => S.smooth_u x hx.1)
    (fun x hx => (S.smooth_u _ (hreflect hx)).comp x
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num)))
    (fun x hx => S.smooth_v x hx.1)
    (fun x hx => (S.smooth_v _ (hreflect hx)).comp x
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num)))
    (k₁ := fun _ => 1) (k₂ := fun _ => 1)
    (fun x hx => ⟨⟨(S.positive_u x hx.1).le,(hvalues x hx.1).1⟩,
      ⟨(S.positive_u _ (hreflect hx)).le,(hvalues _ (hreflect hx)).1⟩,
      ⟨(S.positive_v x hx.1).le,(hvalues x hx.1).2⟩,
      ⟨(S.positive_v _ (hreflect hx)).le,(hvalues _ (hreflect hx)).2⟩⟩)
    (fun _ _ => ⟨by norm_num, le_rfl, le_rfl⟩)
    (fun x hx => by simpa only [one_mul] using ⟨S.equation_u x hx.1,S.equation_v x hx.1⟩)
    (fun x hx => by
      simp only [Function.comp_def, one_mul]
      rw [planeReflection_laplacian, planeReflection_laplacian]
      exact ⟨S.equation_u _ (hreflect hx),S.equation_v _ (hreflect hx)⟩)
    (NormalizedBoundary.Solution.reflection_boundary_order S he s hreflect) hcore
  exact fun x hx => hout x (subset_closure hx)

theorem reflected_order_persists
    (hp : 1 < p) (hq : 1 < q) {M : ℝ} (hM : 0 ≤ M)
    (hvalues : ∀ x ∈ unitDisk.region, S.u x ≤ M ∧ S.v x ≤ M)
    {e : Plane} (he : ‖e‖ = 1) {s₀ : ℝ} (hs₀ : s₀ < 0)
    (horder : ReflectedOrder S e s₀) :
    ∀ᶠ s in 𝓝 s₀, s ≤ 0 → ReflectedOrder S e s := by
  obtain ⟨δ,hδ,hcmp⟩ := reflected_small_complement_comparison S hu hv hp hq hM hvalues he
  have hb : Bornology.IsBounded unitDisk.region :=
    unitDisk.compact.isBounded.subset subset_closure
  have hfin : volume unitDisk.region ≠ ∞ := hb.measure_lt_top.ne
  have hcap := reflectionCap_isOpen unitDisk.isOpen e s₀
  have hcfin : volume (reflectionCap unitDisk.region e s₀) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  obtain ⟨F,hFsub,hF,hvol⟩ := hcap.measurableSet.exists_isCompact_sdiff_lt hcfin
    (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
  have hreal : volume.real (reflectionCap unitDisk.region e s₀ \ F) < δ :=
    ENNReal.toReal_lt_of_lt_ofReal hvol
  have hstrict := reflected_strict_order S hu hv (by linarith) (by linarith) he hs₀ horder
  have hU : Continuous (fun z : ℝ × Plane =>
      S.u (planeReflection e z.1 z.2) - S.u z.2) :=
    (hu.comp (planeReflection_joint_continuous e)).sub (hu.comp continuous_snd)
  have hV : Continuous (fun z : ℝ × Plane =>
      S.v (planeReflection e z.1 z.2) - S.v z.2) :=
    (hv.comp (planeReflection_joint_continuous e)).sub (hv.comp continuous_snd)
  have hpos := compact_strict_pair_positivity_persists (t₀ := s₀)
    (u := fun s x => S.u (planeReflection e s x) - S.u x)
    (v := fun s x => S.v (planeReflection e s x) - S.v x) hF
    (fun x _ => hU.continuousAt) (fun x _ => hV.continuousAt)
    (fun x hx => ⟨sub_pos.mpr (hstrict x (hFsub hx)).1,
      sub_pos.mpr (hstrict x (hFsub hx)).2⟩)
  have harea := reflectionCap_sdiff_area_eventually_lt unitDisk.isOpen.measurableSet hfin
    hF.measurableSet he hreal
  filter_upwards [hpos,harea] with s hps has hs
  exact hcmp s hs F hF has.le
    (fun x hx => ⟨(sub_pos.mp (hps x hx).1).le,(sub_pos.mp (hps x hx).2).le⟩)

/-- Comparison travels from the empty cap to every negative plane, using only
the original solution and the explicit geometry of the unit disk. -/
theorem reflected_order_negative (hp : 1 < p) (hq : 1 < q)
    {e : Plane} (he : ‖e‖ = 1) {b : ℝ} (hb : b < 0) : ReflectedOrder S e b := by
  by_cases hstart : b ≤ -1
  · intro x hx
    rw [disk_cap_initial_empty he hstart] at hx
    exact hx.elim
  have hab : -1 ≤ b := (lt_of_not_ge hstart).le
  let M := max (peak unitDisk S.u) (peak unitDisk S.v)
  have hM : 0 ≤ M := (peak_pos unitDisk S.continuous_u S.positive_u).le.trans
    (le_max_left _ _)
  have hvalues : ∀ x ∈ unitDisk.region, S.u x ≤ M ∧ S.v x ≤ M := by
    intro x hx
    exact ⟨(le_peak unitDisk S.continuous_u (subset_closure hx)).trans (le_max_left _ _),
      (le_peak unitDisk S.continuous_v (subset_closure hx)).trans (le_max_right _ _)⟩
  let J : Set ℝ := Icc (-1) b
  let : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Icc
  let G : Set J := {s | ReflectedOrder S e s.val}
  have hclosed : IsClosed G := (reflected_order_isClosed S hu hv e).preimage continuous_subtype_val
  have hopen : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have hn := reflected_order_persists S hu hv hp hq hM hvalues he
      (lt_of_le_of_lt s.property.2 hb) hs
    have hsub := continuous_subtype_val.continuousAt.eventually hn
    filter_upwards [hsub] with t ht
    exact ht (t.property.2.trans hb.le)
  have hne : G.Nonempty := by
    refine ⟨⟨-1,⟨le_rfl,hab⟩⟩,?_⟩
    intro x hx
    rw [disk_cap_initial_empty he le_rfl] at hx
    exact hx.elim
  have hall : G = univ := (show IsClopen G from ⟨hclosed,hopen⟩).eq_univ hne
  have hh : (⟨b,⟨hab,le_rfl⟩⟩ : J) ∈ G := by rw [hall]; trivial
  exact hh

theorem reflected_order_center (hp : 1 < p) (hq : 1 < q)
    {e : Plane} (he : ‖e‖ = 1) : ReflectedOrder S e 0 := by
  have hsub : Iio (0 : ℝ) ⊆ {s : ℝ | ReflectedOrder S e s} :=
    fun s hs => reflected_order_negative S hu hv hp hq he hs
  have hc := closure_minimal hsub (reflected_order_isClosed S hu hv e)
  have hz : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
    rw [closure_Iio]
    exact (show (0 : ℝ) ≤ 0 from le_rfl)
  exact hc hz

end PlanarPDE.DiskAllPositive
