import LinearTestingWeightIntegrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace RadialPower.ProjectedLinear
open Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The weighted supremum is genuinely finite for continuous closed-domain data.
Its pointwise control is derived before it is used in the PDE comparison. -/
theorem continuous_datum_starGauge {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {f w : E → ℝ} (hf : ContinuousOn f (closure Ω)) (hw : ∀x∈Ω,1≤w x) :
    BddAbove ((fun x => |f x|/w x) '' Ω) ∧ 0 ≤ starGauge Ω w f ∧
      ∀x∈Ω, |f x| ≤ starGauge Ω w f*w x := by
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
  have hbound (x:E) (hx:x∈Ω) : |f x|/w x≤|B| := by
    calc
      _ ≤ |f x|/1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (hw x hx)
      _ ≤ |B| := by simpa only [div_one,Real.norm_eq_abs] using
        (hB x (subset_closure hx)).trans (le_abs_self B)
  have hs := (starGauge_bound (abs_nonneg B) hbound).1
  have hle (x:E) (hx:x∈Ω) : |f x|/w x ≤ starGauge Ω w f :=
    le_csSup hs ⟨x,hx,rfl⟩
  refine ⟨hs,?_,?_⟩
  · by_cases he : Ω.Nonempty
    · obtain ⟨x,hx⟩ := he
      exact (div_nonneg (abs_nonneg _) ((zero_le_one.trans (hw x hx)))).trans (hle x hx)
    · have heq : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp he
      simp [starGauge,heq]
  · intro x hx
    exact (div_le_iff₀ (zero_lt_one.trans_le (hw x hx))).mp (hle x hx)

theorem translationTestingWeight_residual_bound {n : ℕ} {χ : ℝ → ℝ} {B σ : ℝ}
    (hB : ∀r,|χ r|≤B) (hσ : σ≤2) (δ : Fin n→ℝ) (hδ : ∀i,0<δ i)
    (ξ : Fin n→E) (i : Fin n) (j : Fin 2) (x:E) :
    |translationTestingWeight χ (δ i) (ξ i) j x|≤256*B*residualWeight σ δ ξ x := by
  have hB0 : 0≤B := (abs_nonneg (χ 0)).trans (hB 0)
  exact (translationTestingWeight_bound hB hσ (hδ i) (ξ i) x j).trans
    (mul_le_mul_of_nonneg_left ((residualWeight_bounds σ δ ξ hδ x).2 i) (by positivity))

/-- The literal shared multiplier sum has the factor two required when both
component sources are estimated together. All suprema are actual star gauges. -/
theorem actual_linear_sources_weighted_bound {n : ℕ} {Ω : Set E}
    (hb : Bornology.IsBounded Ω) {f g : E → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    {χ : ℝ → ℝ} {B σ : ℝ} (hB : ∀r,|χ r|≤B) (hσ : σ≤2)
    (δ : Fin n→ℝ) (hδ : ∀i,0<δ i) (ξ : Fin n→E)
    (c : (Fin n×Fin 2)→ℝ) :
    ∀x∈Ω,
      |f x+∑i,c i*translationTestingWeight χ (δ i.1) (ξ i.1) i.2 x|+
      |g x+∑i,c i*translationTestingWeight χ (δ i.1) (ξ i.1) i.2 x|≤
        (starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g+
          512*B*(∑i,|c i|))*residualWeight σ δ ξ x := by
  have hfbound := continuous_datum_starGauge hb hf (fun x _ => (residualWeight_bounds σ δ ξ hδ x).1)
  have hgbound := continuous_datum_starGauge hb hg (fun x _ => (residualWeight_bounds σ δ ξ hδ x).1)
  intro x hx
  have hs : |∑i,c i*translationTestingWeight χ (δ i.1) (ξ i.1) i.2 x|≤
      (256*B*(∑i,|c i|))*residualWeight σ δ ξ x := by
    calc
      _ ≤ ∑i,|c i*translationTestingWeight χ (δ i.1) (ξ i.1) i.2 x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑i,|c i| * (256*B*residualWeight σ δ ξ x) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (translationTestingWeight_residual_bound hB hσ δ hδ ξ i.1 i.2 x) (abs_nonneg _)
      _ = _ := by rw [←Finset.sum_mul]; ring
  have ha := abs_add_le (f x) (∑i,c i*translationTestingWeight χ (δ i.1) (ξ i.1) i.2 x)
  have hb' := abs_add_le (g x) (∑i,c i*translationTestingWeight χ (δ i.1) (ξ i.1) i.2 x)
  nlinarith [hfbound.2.2 x hx,hgbound.2.2 x hx]

end RadialPower.ProjectedLinear
