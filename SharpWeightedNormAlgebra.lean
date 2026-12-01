import NonlinearWeightedSize

set_option autoImplicit false

noncomputable section

namespace RadialPower.SharpInverse

open Set
open RadialPower.Residual RadialPower.ProjectedLinear RadialPower.LinearInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem starGauge_add_le {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {w f g : E → ℝ}
    (hw : ∀ x ∈ Ω, 1 ≤ w x)
    (hf : ContinuousOn f (closure Ω))
    (hg : ContinuousOn g (closure Ω)) :
    starGauge Ω w (fun x => f x + g x) ≤
      starGauge Ω w f + starGauge Ω w g := by
  obtain ⟨_, hf0, hfbound⟩ := continuous_datum_starGauge hb hf hw
  obtain ⟨_, hg0, hgbound⟩ := continuous_datum_starGauge hb hg hw
  apply (starGauge_bound (add_nonneg hf0 hg0) ?_).2
  intro x hx
  apply (div_le_iff₀ (zero_lt_one.trans_le (hw x hx))).2
  calc
    |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ starGauge Ω w f * w x + starGauge Ω w g * w x :=
      add_le_add (hfbound x hx) (hgbound x hx)
    _ = (starGauge Ω w f + starGauge Ω w g) * w x := by ring

theorem starGauge_sub_le {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {w f g : E → ℝ}
    (hw : ∀ x ∈ Ω, 1 ≤ w x)
    (hf : ContinuousOn f (closure Ω))
    (hg : ContinuousOn g (closure Ω)) :
    starGauge Ω w (fun x => f x - g x) ≤
      starGauge Ω w f + starGauge Ω w g := by
  obtain ⟨_, hf0, hfbound⟩ := continuous_datum_starGauge hb hf hw
  obtain ⟨_, hg0, hgbound⟩ := continuous_datum_starGauge hb hg hw
  apply (starGauge_bound (add_nonneg hf0 hg0) ?_).2
  intro x hx
  apply (div_le_iff₀ (zero_lt_one.trans_le (hw x hx))).2
  calc
    |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
    _ ≤ starGauge Ω w f * w x + starGauge Ω w g * w x :=
      add_le_add (hfbound x hx) (hgbound x hx)
    _ = (starGauge Ω w f + starGauge Ω w g) * w x := by ring

theorem pairStarGauge_add_le {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {w f g u v : E → ℝ}
    (hw : ∀ x ∈ Ω, 1 ≤ w x)
    (hf : ContinuousOn f (closure Ω))
    (hg : ContinuousOn g (closure Ω))
    (hu : ContinuousOn u (closure Ω))
    (hv : ContinuousOn v (closure Ω)) :
    starGauge Ω w (fun x => f x + u x) +
        starGauge Ω w (fun x => g x + v x) ≤
      (starGauge Ω w f + starGauge Ω w g) +
        (starGauge Ω w u + starGauge Ω w v) := by
  calc
    _ ≤ (starGauge Ω w f + starGauge Ω w u) +
        (starGauge Ω w g + starGauge Ω w v) :=
      add_le_add (starGauge_add_le hb hw hf hu)
        (starGauge_add_le hb hw hg hv)
    _ = _ := by ring

theorem pairStarGauge_sub_le {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {w f g u v : E → ℝ}
    (hw : ∀ x ∈ Ω, 1 ≤ w x)
    (hf : ContinuousOn f (closure Ω))
    (hg : ContinuousOn g (closure Ω))
    (hu : ContinuousOn u (closure Ω))
    (hv : ContinuousOn v (closure Ω)) :
    starGauge Ω w (fun x => f x - u x) +
        starGauge Ω w (fun x => g x - v x) ≤
      (starGauge Ω w f + starGauge Ω w g) +
        (starGauge Ω w u + starGauge Ω w v) := by
  calc
    _ ≤ (starGauge Ω w f + starGauge Ω w u) +
        (starGauge Ω w g + starGauge Ω w v) :=
      add_le_add (starGauge_sub_le hb hw hf hu)
        (starGauge_sub_le hb hw hg hv)
    _ = _ := by ring

end RadialPower.SharpInverse
