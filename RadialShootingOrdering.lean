import RadialShootingODE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- Positivity is propagated by the genuine cooperative radial equations.
The initial zero in E is treated by its integral flux, without a Taylor premise. -/
theorem cooperative_positive {D E dD dE f g : ℝ → ℝ}
    (hD : RegularEquation D dD f) (hE : RegularEquation E dE g)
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

theorem cooperative_strict {D E dD dE f g : ℝ → ℝ}
    (hD : RegularEquation D dD f) (hE : RegularEquation E dE g)
    (hD0 : 0 < D 0) (hE0 : E 0 = 0)
    (hf : ∀ r > 0, 0 < E r → 0 < f r)
    (hg : ∀ r > 0, 0 < D r → 0 < g r) :
    StrictMonoOn D (Ici 0) ∧ StrictMonoOn E (Ici 0) ∧
      ∀ r > 0, D 0 < D r ∧ 0 < E r ∧ 0 < dD r ∧ 0 < dE r := by
  have hpos := cooperative_positive hD hE hD0 hE0 hf hg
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

/-- The strict ordering of the two actual regular radial Liouville solutions.
This is the nonlinear ordering assertion in manuscript Lemma 2.3. -/
theorem solution_ordering {s₁ s₂ : ℝ} (sol₁ : Solution s₁) (sol₂ : Solution s₂)
    (hs : s₁ < s₂) :
    (∀ r > 0, s₂-s₁ < sol₂.u r-sol₁.u r ∧ 0 < sol₁.v r-sol₂.v r) ∧
    StrictMonoOn (fun r => sol₂.u r-sol₁.u r) (Ici 0) ∧
    StrictMonoOn (fun r => sol₁.v r-sol₂.v r) (Ici 0) := by
  have hD := sol₂.equation_u.sub sol₁.equation_u
  have hE := sol₁.equation_v.sub sol₂.equation_v
  have hD0 : 0 < sol₂.u 0-sol₁.u 0 := by rw [sol₂.initial_u, sol₁.initial_u]; linarith
  have hE0 : sol₁.v 0-sol₂.v 0 = 0 := by rw [sol₁.initial_v, sol₂.initial_v]; ring
  have h := cooperative_strict hD hE hD0 hE0
    (fun r _ hh => ?_) (fun r _ hh => ?_)
  · refine ⟨fun r hr => ?_, h.1, h.2.1⟩
    have hh := h.2.2 r hr
    rw [sol₂.initial_u, sol₁.initial_u] at hh
    exact ⟨hh.1, hh.2.1⟩
  · have hh' := Real.exp_lt_exp.mpr (sub_pos.mp hh)
    linarith
  · have hh' := Real.exp_lt_exp.mpr (sub_pos.mp hh)
    linarith

end RadialShooting

#print axioms RadialShooting.cooperative_positive
#print axioms RadialShooting.cooperative_strict
#print axioms RadialShooting.solution_ordering
