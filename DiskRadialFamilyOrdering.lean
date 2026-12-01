import DiskRadialFamilyCrossing
import EndpointRadialBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem regular_monotoneOn_Icc {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    {R : ℝ} (hf : ∀ t ∈ Ioo 0 R, 0 ≤ f t) : MonotoneOn w (Icc 0 R) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (h.continuous.mono (fun _ ht => ht.1))
  · intro r hr
    rw [interior_Icc] at hr
    exact (h.derivative r hr.1.le).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    rw [←h.slope_eq_deriv hr.1.le]
    have hi : 0 ≤ radialMass f r := intervalIntegral.integral_nonneg hr.1.le (by
      intro t ht
      by_cases ht0 : t=0
      · simp [ht0]
      exact mul_nonneg ht.1 (hf t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2.trans_lt hr.2⟩))
    rw [←h.flux hr.1.le] at hi
    exact nonneg_of_mul_nonneg_right hi hr.1

/-- Cooperative comparison allowing the sources to flatten after crossing zero.
The strict seed comes from the actual source at the origin. -/
theorem cooperative_positive_nonstrict {D E dD dE f g : ℝ → ℝ}
    (hD : RegularEquation D dD f) (hE : RegularEquation E dE g)
    (hD0 : 0 < D 0) (hE0 : E 0 = 0) (hg0 : 0 < g 0)
    (hf : ∀ r > 0, 0 < E r → 0 ≤ f r)
    (hg : ∀ r > 0, 0 < D r → 0 ≤ g r) :
    ∀ r > 0, D 0 ≤ D r ∧ 0 < E r := by
  have hnearD : {r | 0 < D r} ∈ 𝓝 (0:ℝ) :=
    (hD.derivative 0 le_rfl).continuousAt.eventually (eventually_gt_nhds hD0)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnearD
  obtain ⟨η,hη,hgnear⟩ := Metric.continuousWithinAt_iff.mp
    (hE.continuous_source 0 (by simp)) (g 0/2) (by positivity)
  let δ := min ε η/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hDi : ∀ t ∈ Icc 0 δ, 0 < D t := by
    intro t ht
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    dsimp [δ] at ht
    linarith [min_le_left ε η,ht.2]
  have hgi : ∀ t ∈ Ioo 0 δ, 0 < g t := by
    intro t ht
    have htnear : dist t 0 < η := by
      rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
      dsimp [δ] at ht
      linarith [min_le_right ε η,ht.2]
    have hh := hgnear ht.1.le htnear
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).1]
  have hEi : ∀ t ∈ Ioc 0 δ, 0 < E t := by
    intro t ht
    have hm := hE.strictMonoOn_Icc hgi
    have hh := hm ⟨le_rfl,hδ.le⟩ ⟨ht.1.le,ht.2⟩ ht.1
    simpa only [hE0] using hh
  have hpositive : ∀ r > 0, 0 < D r ∧ 0 < E r := by
    intro R hR
    by_contra hbad
    have hbad' : D R ≤ 0 ∨ E R ≤ 0 := by simpa only [not_and_or,not_lt] using hbad
    have hδR : δ < R := by
      by_contra! hh
      rcases hbad' with hhD | hhE
      · exact (hDi R ⟨hR.le,hh⟩).not_ge hhD
      · exact (hEi R ⟨hR,hh⟩).not_ge hhE
    let S := {t ∈ Icc δ R | D t ≤ 0} ∪ {t ∈ Icc δ R | E t ≤ 0}
    have hcd : IsClosed {t ∈ Icc δ R | D t ≤ 0} :=
      isClosed_Icc.isClosed_le (hD.continuous.mono (fun _ ht => hδ.le.trans ht.1)) continuousOn_const
    have hce : IsClosed {t ∈ Icc δ R | E t ≤ 0} :=
      isClosed_Icc.isClosed_le (hE.continuous.mono (fun _ ht => hδ.le.trans ht.1)) continuousOn_const
    have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset (hcd.union hce) (by
      intro t ht
      rcases ht with ht | ht <;> exact ht.1)
    have hne : S.Nonempty := by
      refine ⟨R,?_⟩
      rcases hbad' with hh | hh
      · exact Or.inl ⟨⟨hδR.le,le_rfl⟩,hh⟩
      · exact Or.inr ⟨⟨hδR.le,le_rfl⟩,hh⟩
    obtain ⟨τ,hτ⟩ := hcompact.exists_isLeast hne
    have hτI : τ ∈ Icc δ R := by rcases hτ.1 with hh | hh <;> exact hh.1
    have hτ0 : 0 < τ := hδ.trans_le hτI.1
    have hpre : ∀ t ∈ Ioo 0 τ, 0 < D t ∧ 0 < E t := by
      intro t ht
      by_cases htδ : t ≤ δ
      · exact ⟨hDi t ⟨ht.1.le,htδ⟩,hEi t ⟨ht.1,htδ⟩⟩
      · have htI : t ∈ Icc δ R := ⟨(lt_of_not_ge htδ).le,ht.2.le.trans hτI.2⟩
        by_contra hnot
        have hh : D t ≤ 0 ∨ E t ≤ 0 := by simpa only [not_and_or,not_lt] using hnot
        have htS : t ∈ S := by
          rcases hh with hh | hh
          · exact Or.inl ⟨htI,hh⟩
          · exact Or.inr ⟨htI,hh⟩
        exact (not_le_of_gt ht.2) (hτ.2 htS)
    have hmD := regular_monotoneOn_Icc hD (fun t ht => hf t ht.1 (hpre t ht).2)
    have hmE := regular_monotoneOn_Icc hE (fun t ht => hg t ht.1 (hpre t ht).1)
    have hDp : 0 < D τ := hD0.trans_le (hmD ⟨le_rfl,hτ0.le⟩ ⟨hτ0.le,le_rfl⟩ hτ0.le)
    have hEp : 0 < E τ := (hEi δ ⟨hδ,le_rfl⟩).trans_le
      (hmE ⟨hδ.le,hτI.1⟩ ⟨hτ0.le,le_rfl⟩ hτI.1)
    rcases hτ.1 with hh | hh
    · exact hDp.not_ge hh.2
    · exact hEp.not_ge hh.2
  intro r hr
  have hmD := regular_monotoneOn_Icc hD (R:=r) (fun t ht => hf t ht.1 (hpositive t ht.1).2)
  exact ⟨hmD ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩ hr.le,(hpositive r hr).2⟩

theorem positivePower_strict {m x y : ℝ} (hm : 0 < m) (hy : 0 < y) (hxy : x < y) :
    positivePower m x < positivePower m y := by
  rw [positivePower,positivePower,max_eq_left hy.le]
  exact Real.rpow_lt_rpow (le_max_right _ _) (max_lt hxy hy) hm

theorem solution_ordering {p q s₁ s₂ : ℝ} (a : Solution p q s₁) (b : Solution p q s₂)
    (hp : 0 < p) (hq : 0 < q) (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    ∀ r > 0, s₂-s₁ ≤ b.u r-a.u r ∧ 0 < a.v r-b.v r := by
  have hD := b.equation_u.sub a.equation_u
  have hE := a.equation_v.sub b.equation_v
  have hh := cooperative_positive_nonstrict hD hE
    (by rw [a.initial_u,b.initial_u]; linarith)
    (by rw [a.initial_v,b.initial_v]; ring)
    (by
      rw [a.initial_u,b.initial_u]
      linarith [positivePower_strict hq (hs₁.trans hs) hs])
    (by
      intro r hr he
      have hm := positivePower_mono hp.le (sub_pos.mp he).le
      change 0 ≤ -positivePower p (b.v r)- -positivePower p (a.v r)
      linarith)
    (by
      intro r hr hd
      have hm := positivePower_mono hq.le (sub_pos.mp hd).le
      change 0 ≤ -positivePower q (a.u r)- -positivePower q (b.u r)
      linarith)
  intro r hr
  have h := hh r hr
  rw [a.initial_u,b.initial_u] at h
  exact h

end DiskRadialFamily
#print axioms DiskRadialFamily.regular_monotoneOn_Icc
#print axioms DiskRadialFamily.cooperative_positive_nonstrict
#print axioms DiskRadialFamily.solution_ordering

