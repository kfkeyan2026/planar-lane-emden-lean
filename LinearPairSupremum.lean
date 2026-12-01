import LinearTestingSourceBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace RadialPower.LinearInverse
open ProjectedLinear Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

def pairSupremum (Ω:Set E) (u v:E→ℝ) : ℝ :=
  sSup ((fun x=>|u x|+|v x|) '' Ω)

/-- The true supremum is finite before any use of conditional completeness.
A positive supremum supplies an actual point suitable for normalization. -/
theorem continuous_pair_supremum {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {u v:E→ℝ} (hu:ContinuousOn u (closure Ω)) (hv:ContinuousOn v (closure Ω)) :
    BddAbove ((fun x=>|u x|+|v x|) '' Ω) ∧ 0≤pairSupremum Ω u v ∧
      (∀x∈Ω,|u x|+|v x|≤pairSupremum Ω u v) ∧
      (0<pairSupremum Ω u v → ∃x∈Ω,pairSupremum Ω u v/2≤|u x|+|v x|) := by
  obtain ⟨B,hB⟩:=hb.isCompact_closure.exists_bound_of_continuousOn (hu.abs.add hv.abs)
  have hbounded:BddAbove ((fun x=>|u x|+|v x|) '' Ω) := by
    refine ⟨|B|,?_⟩
    rintro y ⟨x,hx,rfl⟩
    have hh:=hB x (subset_closure hx)
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hh
    exact hh.trans (le_abs_self B)
  have hpoint:∀x∈Ω,|u x|+|v x|≤pairSupremum Ω u v :=
    fun x hx=>le_csSup hbounded ⟨x,hx,rfl⟩
  refine ⟨hbounded,?_,hpoint,?_⟩
  · by_cases he:Ω.Nonempty
    · obtain ⟨x,hx⟩:=he
      exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hpoint x hx)
    · simp [pairSupremum,Set.not_nonempty_iff_eq_empty.mp he]
  · intro hp
    have he:Ω.Nonempty := by
      by_contra h
      simp [pairSupremum,Set.not_nonempty_iff_eq_empty.mp h] at hp
    obtain ⟨y,hy,hylt⟩:=exists_lt_of_lt_csSup (he.image (fun x=>|u x|+|v x|))
      (show pairSupremum Ω u v/2<pairSupremum Ω u v by linarith)
    obtain ⟨x,hx,rfl⟩:=hy
    exact ⟨x,hx,hylt.le⟩

/-- The original sum of component suprema is controlled with the genuine
factor two, including the empty-domain case. -/
theorem component_suprema_le_pair {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {u v:E→ℝ} (hu:ContinuousOn u (closure Ω)) (hv:ContinuousOn v (closure Ω)) :
    starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v≤2*pairSupremum Ω u v := by
  have hh:=continuous_pair_supremum hb hu hv
  exact (paired_starGauge_bound hh.2.1 (fun _ _=>by norm_num)
    (fun x hx=>by simpa only [div_one] using hh.2.2.1 x hx)).2.2

end RadialPower.LinearInverse
