import LinearEntireFourRadial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

/-- The accepted two-dimensional first-zero argument applies to the genuine
four-dimensional equation after proving its own weighted flux positivity.
Proof adapted from RadialShootingOrdering.cooperative_positive, preserving
the same argument but using the newly proved four-dimensional flux. -/
theorem four_cooperative_positive {D E dD dE f g : ℝ → ℝ}
    (hD : FourRadialEquation D dD f) (hE : FourRadialEquation E dE g)
    (hD0 : 0 < D 0) (hE0 : E 0 = 0)
    (hf : ∀ r > 0, 0 < E r → 0 < f r)
    (hg : ∀ r > 0, 0 < D r → 0 < g r) :
    ∀ r > 0, 0 < D r ∧ 0 < E r := by
  have hnear : {r | 0 < D r} ∈ 𝓝 (0:ℝ) :=
    (hD.derivative 0 le_rfl).continuousAt.eventually (eventually_gt_nhds hD0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hDi : ∀ t ∈ Icc 0 δ, 0 < D t := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    dsimp [δ] at ht
    linarith [ht.2]
  have hEi : ∀ t ∈ Ioc 0 δ, 0 < E t := by
    intro t ht
    have hm := hE.strictMonoOn_Icc (R := δ)
      (fun x hx => hg x hx.1 (hDi x ⟨hx.1.le, hx.2.le⟩))
    have hh := hm ⟨le_rfl, hδ.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    simpa only [hE0] using hh
  intro R hR
  by_contra hbad
  have hbad' : D R ≤ 0 ∨ E R ≤ 0 := by
    simpa only [not_and_or, not_lt] using hbad
  have hδR : δ < R := by
    by_contra! hh
    rcases hbad' with hhD | hhE
    · exact (hDi R ⟨hR.le, hh⟩).not_ge hhD
    · exact (hEi R ⟨hR, hh⟩).not_ge hhE
  let S := {t ∈ Icc δ R | D t ≤ 0} ∪ {t ∈ Icc δ R | E t ≤ 0}
  have hcd : IsClosed {t ∈ Icc δ R | D t ≤ 0} :=
    isClosed_Icc.isClosed_le (hD.continuous.mono (fun _ ht => hδ.le.trans ht.1)) continuousOn_const
  have hce : IsClosed {t ∈ Icc δ R | E t ≤ 0} :=
    isClosed_Icc.isClosed_le (hE.continuous.mono (fun _ ht => hδ.le.trans ht.1)) continuousOn_const
  have hcompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (hcd.union hce) (by
      intro t ht
      rcases ht with ht | ht <;> exact ht.1)
  have hne : S.Nonempty := by
    refine ⟨R, ?_⟩
    rcases hbad' with hh | hh
    · exact Or.inl ⟨⟨hδR.le, le_rfl⟩, hh⟩
    · exact Or.inr ⟨⟨hδR.le, le_rfl⟩, hh⟩
  obtain ⟨τ, hτ⟩ := hcompact.exists_isLeast hne
  have hτI : τ ∈ Icc δ R := by rcases hτ.1 with hh | hh <;> exact hh.1
  have hτ0 : 0 < τ := hδ.trans_le hτI.1
  have hpre : ∀ t ∈ Ioo 0 τ, 0 < D t ∧ 0 < E t := by
    intro t ht
    by_cases htδ : t ≤ δ
    · exact ⟨hDi t ⟨ht.1.le, htδ⟩, hEi t ⟨ht.1, htδ⟩⟩
    · have htI : t ∈ Icc δ R := ⟨(lt_of_not_ge htδ).le, ht.2.le.trans hτI.2⟩
      by_contra hnot
      have hh : D t ≤ 0 ∨ E t ≤ 0 := by
        simpa only [not_and_or, not_lt] using hnot
      have htS : t ∈ S := by
        rcases hh with hh | hh
        · exact Or.inl ⟨htI, hh⟩
        · exact Or.inr ⟨htI, hh⟩
      exact (not_le_of_gt ht.2) (hτ.2 htS)
  have hmD := hD.strictMonoOn_Icc (R := τ) (fun t ht => hf t ht.1 (hpre t ht).2)
  have hmE := hE.strictMonoOn_Icc (R := τ) (fun t ht => hg t ht.1 (hpre t ht).1)
  have hDp : 0 < D τ := hD0.trans (hmD ⟨le_rfl, hτ0.le⟩ ⟨hτ0.le, le_rfl⟩ hτ0)
  have hEp : 0 < E τ := by
    have hh := hmE ⟨le_rfl, hτ0.le⟩ ⟨hτ0.le, le_rfl⟩ hτ0
    simpa only [hE0] using hh
  rcases hτ.1 with hh | hh
  · exact hDp.not_ge hh.2
  · exact hEp.not_ge hh.2

theorem four_cooperative_strict {D E dD dE f g : ℝ → ℝ}
    (hD : FourRadialEquation D dD f) (hE : FourRadialEquation E dE g)
    (hD0 : 0 < D 0) (hE0 : E 0 = 0)
    (hf : ∀ r > 0, 0 < E r → 0 < f r)
    (hg : ∀ r > 0, 0 < D r → 0 < g r) :
    StrictMonoOn D (Ici 0) ∧ StrictMonoOn E (Ici 0) ∧
      ∀ r > 0, D 0 < D r ∧ 0 < E r ∧ 0 < dD r ∧ 0 < dE r := by
  have hpos := four_cooperative_positive hD hE hD0 hE0 hf hg
  have hdD : ∀ r > 0, 0 < dD r :=
    fun r hr => hD.slope_pos hr (fun t ht => hf t ht.1 (hpos t ht.1).2)
  have hdE : ∀ r > 0, 0 < dE r :=
    fun r hr => hE.slope_pos hr (fun t ht => hg t ht.1 (hpos t ht.1).1)
  have hmD : StrictMonoOn D (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hD.continuous
    intro r hr
    rw [interior_Ici] at hr
    rw [← hD.slope_eq_deriv (le_of_lt hr)]
    exact hdD r hr
  have hmE : StrictMonoOn E (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hE.continuous
    intro r hr
    rw [interior_Ici] at hr
    rw [← hE.slope_eq_deriv (le_of_lt hr)]
    exact hdE r hr
  exact ⟨hmD, hmE, fun r hr =>
    ⟨hmD (by simp) hr.le hr, (hpos r hr).2, hdD r hr, hdE r hr⟩⟩

/-- The non-ground-state sign direction for the reduced frequency-one
system forces the original, unreduced first component to grow at least
linearly; this rules out a bounded first angular coefficient. -/
theorem four_cooperative_lift_unbounded {D E dD dE f g : ℝ → ℝ}
    (hD : FourRadialEquation D dD f) (hE : FourRadialEquation E dE g)
    (hD0 : 0 < D 0) (hE0 : E 0 = 0)
    (hf : ∀ r > 0, 0 < E r → 0 < f r)
    (hg : ∀ r > 0, 0 < D r → 0 < g r) (M : ℝ) :
    ∃ r > 0, M < r * D r := by
  let r := (max M 0 + 1) / D 0
  have hr : 0 < r := div_pos (by positivity) hD0
  have hd := (four_cooperative_strict hD hE hD0 hE0 hf hg).2.2 r hr
  refine ⟨r, hr, ?_⟩
  have he : r * D 0 = max M 0 + 1 := by
    dsimp [r]
    exact div_mul_cancel₀ _ hD0.ne'
  have hlt := mul_lt_mul_of_pos_left hd.1 hr
  rw [he] at hlt
  linarith [le_max_left M 0]

end RadialPower.LinearInverse
