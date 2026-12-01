import NormalizedBoundaryKelvinReflection
import NormalizedBoundaryWeightedCore
import NormalizedBoundaryCapMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal
namespace PlanarPDE.NormalizedBoundary.KelvinDirichletPair

variable {Ω : Set Plane} {R p q : ℝ} (S : KelvinDirichletPair Ω R p q)

theorem reflected_order_isClosed (e : Plane) : IsClosed {s : ℝ | S.ReflectedOrder e s} := by
  have hc (x : Plane) : Continuous (fun s : ℝ => planeReflection e s x) :=
    (planeReflection_joint_continuous e).comp (continuous_id.prodMk continuous_const)
  have hclosed (x : Plane) : IsClosed {s : ℝ | s ≤ ⟪e,x⟫_ℝ ∨
      S.u x ≤ S.u (planeReflection e s x) ∧ S.v x ≤ S.v (planeReflection e s x)} :=
    (isClosed_le continuous_id continuous_const).union
      ((isClosed_le continuous_const (S.continuous_u.comp (hc x))).inter
        (isClosed_le continuous_const (S.continuous_v.comp (hc x))))
  have hall := isClosed_iInter (fun x : Plane => isClosed_iInter (fun _ : x ∈ Ω => hclosed x))
  convert hall using 1
  ext s
  simp only [mem_iInter,mem_ofPred_eq]
  constructor
  · intro hs x hx
    by_cases h : ⟪e,x⟫_ℝ < s
    · exact Or.inr (hs x ⟨hx,h⟩)
    · exact Or.inl (le_of_not_gt h)
  · intro hs x hx
    exact (hs x hx.1).resolve_left (not_le_of_gt hx.2)

/-- A single small-complement budget works for every reflected cap. All
coefficients and the boundary order come from the same weighted solution. -/
theorem reflected_small_complement_comparison
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hp : 1 < p) (hq : 1 < q) (hR : 0 < R)
    (hzero : (0 : Plane) ∉ Ω) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hvalues : ∀ x ∈ Ω, S.u x ≤ M ∧ S.v x ≤ M)
    (hweight : ∀ x ∈ Ω, kelvinWeight 0 R x ≤ K)
    {e : Plane} (he : ‖e‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, s ≤ 0 →
      MapsTo (planeReflection e s) (reflectionCap Ω e s) Ω →
      ∀ F : Set Plane, IsCompact F → volume.real (reflectionCap Ω e s \ F) ≤ δ →
        (∀ x ∈ F, S.u x ≤ S.u (planeReflection e s x) ∧
          S.v x ≤ S.v (planeReflection e s x)) → S.ReflectedOrder e s := by
  let C := K * (p * M ^ (p-1) + q * M ^ (q-1))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg hK (add_nonneg
      (mul_nonneg (by linarith) (Real.rpow_nonneg hM _))
      (mul_nonneg (by linarith) (Real.rpow_nonneg hM _)))
  obtain ⟨δ,hδ,hcmp⟩ := cooperative_small_measure_in_bounded_region hbΩ hC
  refine ⟨δ,hδ,?_⟩
  intro s hs hreflect F hF hvol hcore
  have hcap := reflectionCap_isOpen hΩ e s
  have hprop : CooperativeMaximumProperty (reflectionCap Ω e s \ F) C :=
    hcmp _ (hcap.sdiff hF.isClosed) (fun x hx => hx.1.1) hvol
  have hout := weighted_lane_emden_comparison_off_compact_core hF.isClosed hp hq hM hK
    hprop S.continuous_u.continuousOn
    (S.continuous_u.comp (planeReflection_contDiff e s).continuous).continuousOn
    S.continuous_v.continuousOn
    (S.continuous_v.comp (planeReflection_contDiff e s).continuous).continuousOn
    (fun x hx => S.smooth_u x hx.1)
    (fun x hx => (S.smooth_u _ (hreflect hx)).comp x
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num)))
    (fun x hx => S.smooth_v x hx.1)
    (fun x hx => (S.smooth_v _ (hreflect hx)).comp x
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num)))
    (k₁ := kelvinWeight 0 R) (k₂ := fun x => kelvinWeight 0 R (planeReflection e s x))
    (fun x hx => ⟨⟨(S.positive_u x hx.1).le,(hvalues x hx.1).1⟩,
      ⟨(S.positive_u _ (hreflect hx)).le,(hvalues _ (hreflect hx)).1⟩,
      ⟨(S.positive_v x hx.1).le,(hvalues x hx.1).2⟩,
      ⟨(S.positive_v _ (hreflect hx)).le,(hvalues _ (hreflect hx)).2⟩⟩)
    (fun x hx => ⟨kelvinWeight_nonneg _ _ _,
      kelvinWeight_reflection_mono he hs hR.le hx.2.le
        (fun hh => hzero (hh ▸ hreflect hx)),hweight _ (hreflect hx)⟩)
    (fun x hx => ⟨S.equation_u x hx.1,S.equation_v x hx.1⟩)
    (fun x hx => by
      simp only [Function.comp_def]
      rw [planeReflection_laplacian,planeReflection_laplacian]
      exact ⟨S.equation_u _ (hreflect hx),S.equation_v _ (hreflect hx)⟩)
    (S.reflected_boundary_order hΩ he s hreflect) hcore
  exact fun x hx => hout x (subset_closure hx)

/-- Strict comparison on a compact core and the actual continuous cap area
continue an already established comparison across a stopping parameter. -/
theorem reflected_order_persists
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hp : 1 < p) (hq : 1 < q) (hR : 0 < R)
    (hzero : (0 : Plane) ∉ Ω) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hvalues : ∀ x ∈ Ω, S.u x ≤ M ∧ S.v x ≤ M)
    (hweight : ∀ x ∈ Ω, kelvinWeight 0 R x ≤ K)
    {e : Plane} (he : ‖e‖ = 1) {s₀ : ℝ} (hs₀ : s₀ < 0)
    (hreflect₀ : MapsTo (planeReflection e s₀) (reflectionCap Ω e s₀) Ω)
    (horder : S.ReflectedOrder e s₀) :
    ∀ᶠ s in 𝓝 s₀, s ≤ 0 →
      MapsTo (planeReflection e s) (reflectionCap Ω e s) Ω → S.ReflectedOrder e s := by
  obtain ⟨δ,hδ,hcmp⟩ := S.reflected_small_complement_comparison hΩ hbΩ hp hq hR
    hzero hM hK hvalues hweight he
  have hfin : volume Ω ≠ ∞ := hbΩ.measure_lt_top.ne
  have hcap := reflectionCap_isOpen hΩ e s₀
  have hcfin : volume (reflectionCap Ω e s₀) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  obtain ⟨F,hFsub,hF,hvol⟩ := hcap.measurableSet.exists_isCompact_sdiff_lt hcfin
    (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
  have hreal : volume.real (reflectionCap Ω e s₀ \ F) < δ := by
    exact (ENNReal.toReal_lt_of_lt_ofReal hvol)
  have hstrict := S.reflected_strict_order hΩ (by linarith) (by linarith) he hs₀ hR
    hzero hreflect₀ horder
  have hU : Continuous (fun z : ℝ × Plane =>
      S.u (planeReflection e z.1 z.2) - S.u z.2) :=
    (S.continuous_u.comp (planeReflection_joint_continuous e)).sub
      (S.continuous_u.comp continuous_snd)
  have hV : Continuous (fun z : ℝ × Plane =>
      S.v (planeReflection e z.1 z.2) - S.v z.2) :=
    (S.continuous_v.comp (planeReflection_joint_continuous e)).sub
      (S.continuous_v.comp continuous_snd)
  have hpos := compact_strict_pair_positivity_persists (t₀ := s₀)
    (u := fun s x => S.u (planeReflection e s x) - S.u x)
    (v := fun s x => S.v (planeReflection e s x) - S.v x) hF
    (fun x _ => hU.continuousAt) (fun x _ => hV.continuousAt)
    (fun x hx => ⟨sub_pos.mpr (hstrict x (hFsub hx)).1,
      sub_pos.mpr (hstrict x (hFsub hx)).2⟩)
  have harea := reflectionCap_sdiff_area_eventually_lt hΩ.measurableSet hfin
    hF.measurableSet he hreal
  filter_upwards [hpos,harea] with s hps has hs hreflect
  exact hcmp s hs hreflect F hF has.le
    (fun x hx => ⟨(sub_pos.mp (hps x hx).1).le,(sub_pos.mp (hps x hx).2).le⟩)

/-- Moving planes along an entire geometrically admissible negative interval.
No reflected comparison, coefficient smallness, or solution-dependent travel
is assumed: the initial cap is empty and continuation is proved above. -/
theorem reflected_order_full_travel
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hp : 1 < p) (hq : 1 < q) (hR : 0 < R)
    (hzero : (0 : Plane) ∉ Ω) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hvalues : ∀ x ∈ Ω, S.u x ≤ M ∧ S.v x ≤ M)
    (hweight : ∀ x ∈ Ω, kelvinWeight 0 R x ≤ K)
    {e : Plane} (he : ‖e‖ = 1) {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    (hempty : reflectionCap Ω e a = ∅)
    (hreflect : ∀ s ∈ Icc a b,
      MapsTo (planeReflection e s) (reflectionCap Ω e s) Ω) :
    ∀ s ∈ Icc a b, S.ReflectedOrder e s := by
  let J : Set ℝ := Icc a b
  let : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Icc
  let G : Set J := {s | S.ReflectedOrder e s.val}
  have hclosed : IsClosed G := (S.reflected_order_isClosed e).preimage continuous_subtype_val
  have hopen : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have hn := S.reflected_order_persists hΩ hbΩ hp hq hR hzero hM hK hvalues hweight he
      (lt_of_le_of_lt s.property.2 hb) (hreflect s s.property) hs
    have hsub := continuous_subtype_val.continuousAt.eventually hn
    filter_upwards [hsub] with t ht
    exact ht (t.property.2.trans hb.le) (hreflect t t.property)
  have hne : G.Nonempty := by
    refine ⟨⟨a,⟨le_rfl,hab⟩⟩,?_⟩
    intro x hx
    rw [hempty] at hx
    exact hx.elim
  have hall : G = univ := (show IsClopen G from ⟨hclosed,hopen⟩).eq_univ hne
  intro s hs
  have hh : (⟨s,hs⟩ : J) ∈ G := by rw [hall]; trivial
  exact hh

/-- The final analytic moving-plane theorem has only fixed geometric travel
assumptions. All size and small-measure budgets are derived internally from
compactness of the closure and its separation from the inversion center. -/
theorem reflected_order_full_geometric_travel
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hp : 1 < p) (hq : 1 < q) (hR : 0 < R)
    (hzero : (0 : Plane) ∉ closure Ω)
    {e : Plane} (he : ‖e‖ = 1) {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    (hempty : reflectionCap Ω e a = ∅)
    (hreflect : ∀ s ∈ Icc a b,
      MapsTo (planeReflection e s) (reflectionCap Ω e s) Ω) :
    ∀ s ∈ Icc a b,
      (∀ x ∈ closure (reflectionCap Ω e s),
        S.u x ≤ S.u (planeReflection e s x) ∧ S.v x ≤ S.v (planeReflection e s x)) ∧
      (∀ x ∈ reflectionCap Ω e s,
        S.u x < S.u (planeReflection e s x) ∧ S.v x < S.v (planeReflection e s x)) := by
  have hcompact : IsCompact (closure Ω) := hbΩ.isCompact_closure
  obtain ⟨Cu,hCu⟩ := hcompact.exists_bound_of_continuousOn S.continuous_u.continuousOn
  obtain ⟨Cv,hCv⟩ := hcompact.exists_bound_of_continuousOn S.continuous_v.continuousOn
  have hkw : ContinuousOn (kelvinWeight 0 R) (closure Ω) := by
    apply ContinuousOn.pow
    apply continuousOn_const.div (continuous_id.dist continuous_const).continuousOn
    intro x hx
    exact dist_ne_zero.mpr (fun h => hzero (h ▸ hx))
  obtain ⟨Ck,hCk⟩ := hcompact.exists_bound_of_continuousOn hkw
  let M := max 0 (max Cu Cv)
  let K := max 0 Ck
  have hM : 0 ≤ M := le_max_left _ _
  have hK : 0 ≤ K := le_max_left _ _
  have hvalues : ∀ x ∈ Ω, S.u x ≤ M ∧ S.v x ≤ M := by
    intro x hx
    constructor
    · exact (le_abs_self _).trans ((hCu x (subset_closure hx)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (le_abs_self _).trans ((hCv x (subset_closure hx)).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  have hweight : ∀ x ∈ Ω, kelvinWeight 0 R x ≤ K := by
    intro x hx
    exact (le_abs_self _).trans ((hCk x (subset_closure hx)).trans (le_max_right _ _))
  have hzeroΩ : (0 : Plane) ∉ Ω := fun hx => hzero (subset_closure hx)
  have htravel := S.reflected_order_full_travel hΩ hbΩ hp hq hR hzeroΩ hM hK
    hvalues hweight he hab hb hempty hreflect
  intro s hs
  exact ⟨S.reflected_order_closure (htravel s hs),
    S.reflected_strict_order hΩ (by linarith) (by linarith) he (hs.2.trans_lt hb)
      hR hzeroΩ (hreflect s hs) (htravel s hs)⟩

end PlanarPDE.NormalizedBoundary.KelvinDirichletPair

