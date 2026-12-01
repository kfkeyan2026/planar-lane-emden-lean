import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform

set_option autoImplicit false
noncomputable section
open Set Metric

namespace RadialPower.CenterSelection

/-- A genuine isolated zero on a compact set quantitatively localizes all
zeros of uniformly close fields. No existence of a zero of the perturbed
field is asserted or assumed here. -/
theorem compact_zero_localization {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : Set E} {a : E} {f : E → F}
    (hK : IsCompact K) (hf : ContinuousOn f K)
    (hzero : ∀ x ∈ K, f x = 0 → x = a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : E → F),
      (∀ x ∈ K, ‖g x - f x‖ < δ) →
      ∀ x ∈ K, g x = 0 → ‖x - a‖ < ε := by
  let L : Set E := K ∩ {x | ε ≤ ‖x - a‖}
  have hL : IsCompact L := hK.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hn (x : E) (hx : x ∈ L) : f x ≠ 0 := by
    intro hz
    have he := hzero x hx.1 hz
    subst x
    have hbad : ε ≤ 0 := by simpa using hx.2
    exact not_le_of_gt hε hbad
  by_cases he : L.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hL.exists_isMinOn he (hf.mono inter_subset_left).norm
    have hp : 0 < ‖f x‖ := norm_pos_iff.mpr (hn x hx)
    refine ⟨‖f x‖ / 2, half_pos hp, ?_⟩
    intro g hg y hy hz
    by_contra hny
    have hyL : y ∈ L := ⟨hy, le_of_not_gt hny⟩
    have hl : ‖f x‖ ≤ ‖f y‖ := hmin hyL
    have hu := hg y hy
    rw [hz, zero_sub, norm_neg] at hu
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro g _ x hx _
    by_contra hnx
    exact he ⟨x, hx, le_of_not_gt hnx⟩

/-- Uniform convergence to a field with a unique compact-set zero forces
all zeros of every approximating field into every neighborhood, uniformly
over any additional parameters. -/
theorem uniformly_close_zeros_localize {E F T : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : Set E} {a : E} {f : E → F} {g : ℝ → T → E → F}
    (hK : IsCompact K) (hf : ContinuousOn f K)
    (hzero : ∀ x ∈ K, f x = 0 → x = a)
    (hclose : ∀ δ > 0, ∃ P : ℝ, ∀ p ≥ P, ∀ t x, x ∈ K →
      ‖g p t x - f x‖ < δ) :
    ∀ ε > 0, ∃ P : ℝ, ∀ p ≥ P, ∀ t x, x ∈ K → g p t x = 0 →
      ‖x - a‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hloc⟩ := compact_zero_localization hK hf hzero hε
  obtain ⟨P, hP⟩ := hclose δ hδ
  exact ⟨P, fun p hp t => hloc (g p t) (hP p hp t)⟩

end RadialPower.CenterSelection
