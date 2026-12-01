import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
The one-dimensional differential argument for Lemma `lem:disk-radial-ratio`.
This file explicitly assumes the radial ODE. The PDE bridge is a separate file.
No monotonicity or integral representation of the solution is assumed.
-/
namespace PlanarRadial
open Set
open scoped ContDiff

theorem radial_source_bound
    (w₁ w₂ f : ℝ → ℝ)
    (hc : ContinuousOn w₁ (Ico 0 1))
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt w₁ (w₂ r) r)
    (hf : AntitoneOn f (Ioo 0 1))
    (hODE : ∀ r ∈ Ioo 0 1, w₂ r + w₁ r / r = -f r)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    2 * w₁ r + r * f r ≤ 0 := by
  let g : ℝ → ℝ := fun t => t * w₁ t + t ^ 2 * f r / 2
  have hgcont : ContinuousOn g (Icc 0 r) := by
    exact (continuousOn_id.mul (hc.mono (by intro x hx; exact ⟨hx.1, hx.2.trans_lt hr.2⟩))).add
      ((continuousOn_id.pow 2).mul continuousOn_const |>.div_const 2)
  have hgd : ∀ t ∈ Ioo 0 r, HasDerivAt g (t * (f r - f t)) t := by
    intro t ht
    have ht1 : t ∈ Ioo 0 1 := ⟨ht.1, ht.2.trans hr.2⟩
    have heq := hODE t ht1
    have htn : t ≠ 0 := ne_of_gt ht.1
    have halg : w₁ t + t * w₂ t + 2 * t * f r / 2 = t * (f r - f t) := by
      field_simp at heq
      nlinarith
    convert! ((hasDerivAt_id t).mul (hd t ht1)).add
      (((hasDerivAt_id t).pow 2).mul_const (f r) |>.div_const 2) using 1 <;>
      dsimp [g] at * <;> try simp only [one_mul, pow_one, mul_one] at *
    exact halg.symm
  have hganti : AntitoneOn g (Icc 0 r) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r) hgcont
    · intro t ht
      exact (hgd t (by simpa using ht)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioo 0 r := by simpa using ht
      exact mul_nonpos_of_nonneg_of_nonpos ht'.1.le
        (sub_nonpos.mpr (hf ⟨ht'.1, ht'.2.trans hr.2⟩ hr ht'.2.le))
  have hg := hganti ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩ hr.1.le
  dsimp [g] at hg
  have hmul : r * (2 * w₁ r + r * f r) ≤ 0 := by nlinarith
  by_contra h; exact (not_lt_of_ge hmul) (mul_pos hr.1 (lt_of_not_ge h))

theorem radial_derivative_quotient_monotone
    (w₁ w₂ f : ℝ → ℝ)
    (hc : ContinuousOn w₁ (Ico 0 1))
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt w₁ (w₂ r) r)
    (hf : AntitoneOn f (Ioo 0 1))
    (hODE : ∀ r ∈ Ioo 0 1, w₂ r + w₁ r / r = -f r) :
    MonotoneOn (fun r => w₁ r / r) (Ioo 0 1) := by
  have hq : ∀ r ∈ Ioo 0 1, HasDerivAt (fun t => w₁ t / t)
      ((w₂ r * r - w₁ r) / r ^ 2) r := by
    intro r hr
    convert! (hd r hr).div (hasDerivAt_id r) (ne_of_gt hr.1) using 1 <;> simp
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
  · intro r hr
    exact (hq r hr).continuousAt.continuousWithinAt
  · intro r hr
    exact (hq r (by simpa using hr)).hasDerivWithinAt
  · intro r hr
    have hr' : r ∈ Ioo 0 1 := by simpa using hr
    have hb := radial_source_bound w₁ w₂ f hc hd hf hODE hr'
    have he := hODE r hr'
    have hn : r ≠ 0 := ne_of_gt hr'.1
    have he' : w₂ r * r + w₁ r = -f r * r := by
      have he'' := congrArg (fun z : ℝ => z * r) he
      simpa [add_mul, hn] using he''
    exact div_nonneg (by nlinarith) (sq_nonneg r)

theorem radial_boundary_tangent_bound
    (w w₁ : ℝ → ℝ)
    (hc : ContinuousOn w (Icc 0 1))
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt w (w₁ r) r)
    (hm : MonotoneOn (fun r => w₁ r / r) (Ioo 0 1))
    (hb : w 1 = 0) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    w₁ r * (1 - r ^ 2) + 2 * r * w r ≤ 0 := by
  let g : ℝ → ℝ := fun t => w t - (w₁ r / r) * t ^ 2 / 2
  have hgcont : ContinuousOn g (Icc r 1) := by
    exact (hc.mono (by intro x hx; exact ⟨hr.1.le.trans hx.1, hx.2⟩)).sub
      ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2)
  have hgd : ∀ t ∈ Ioo r 1, HasDerivAt g (w₁ t - w₁ r / r * t) t := by
    intro t ht
    convert! (hd t ⟨hr.1.trans ht.1, ht.2⟩).sub
      (((hasDerivAt_id t).pow 2).const_mul (w₁ r / r) |>.div_const 2) using 1 <;>
      dsimp [g] <;> ring
  have hgmono : MonotoneOn g (Icc r 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r 1) hgcont
    · intro t ht
      exact (hgd t (by simpa using ht)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioo r 1 := by simpa using ht
      have ht0 : 0 < t := hr.1.trans ht'.1
      have hm' := hm hr ⟨ht0, ht'.2⟩ ht'.1.le
      have h : (w₁ r / r) * t ≤ w₁ t := (le_div_iff₀ ht0).mp hm'
      linarith
  have hg := hgmono ⟨le_rfl, hr.2.le⟩ ⟨hr.2.le, le_rfl⟩ hr.2.le
  dsimp [g] at hg
  rw [hb] at hg
  have hn : r ≠ 0 := ne_of_gt hr.1
  have hh : (w₁ r * (1 - r ^ 2) + 2 * r * w r) / (2 * r) ≤ 0 := by
    calc
      _ = (w r - w₁ r / r * r ^ 2 / 2) - (0 - w₁ r / r * 1 ^ 2 / 2) := by
        field_simp; ring
      _ ≤ 0 := sub_nonpos.mpr hg
  have h := (div_le_iff₀ (by nlinarith [hr.1] : 0 < 2 * r)).mp hh
  simpa using h

theorem radial_ratio_antitone_of_ode
    (w w₁ w₂ f : ℝ → ℝ)
    (hc : ContinuousOn w (Icc 0 1))
    (hc₁ : ContinuousOn w₁ (Ico 0 1))
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt w (w₁ r) r)
    (hd₁ : ∀ r ∈ Ioo 0 1, HasDerivAt w₁ (w₂ r) r)
    (hf : AntitoneOn f (Ioo 0 1))
    (hODE : ∀ r ∈ Ioo 0 1, w₂ r + w₁ r / r = -f r)
    (hb : w 1 = 0) :
    AntitoneOn (fun r => w r / (1 - r ^ 2)) (Ioo 0 1) := by
  have hm := radial_derivative_quotient_monotone w₁ w₂ f hc₁ hd₁ hf hODE
  have hq : ∀ r ∈ Ioo 0 1, HasDerivAt (fun t => w t / (1 - t ^ 2))
      ((w₁ r * (1 - r ^ 2) + 2 * r * w r) / (1 - r ^ 2) ^ 2) r := by
    intro r hr
    have hn : 1 - r ^ 2 ≠ 0 := by rcases hr with ⟨hlo, hhi⟩; nlinarith
    convert! (hd r hr).div ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2)) hn using 1 <;>
      dsimp <;> ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
  · intro r hr
    exact (hq r hr).continuousAt.continuousWithinAt
  · intro r hr
    exact (hq r (by simpa using hr)).hasDerivWithinAt
  · intro r hr
    exact div_nonpos_of_nonpos_of_nonneg
      (radial_boundary_tangent_bound w w₁ hc hd hm hb (by simpa using hr)) (sq_nonneg _)

theorem radial_ratio_consequence
    (w : ℝ → ℝ)
    (hw : ∀ r ∈ Ioo 0 1, 0 < w r)
    (hm : AntitoneOn (fun r => w r / (1 - r ^ 2)) (Ioo 0 1))
    {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ < 1) :
    w r₁ / w r₀ ≤ (1 - r₁ ^ 2) / (1 - r₀ ^ 2) ∧
      (1 - r₁ ^ 2) / (1 - r₀ ^ 2) < 1 := by
  have hr₀ : r₀ ∈ Ioo 0 1 := ⟨h₀, h₁.trans h₂⟩
  have hr₁ : r₁ ∈ Ioo 0 1 := ⟨h₀.trans h₁, h₂⟩
  have hp₀ : 0 < 1 - r₀ ^ 2 := by nlinarith
  have hp₁ : 0 < 1 - r₁ ^ 2 := by nlinarith
  have hcomp := (div_le_div_iff₀ hp₁ hp₀).mp (hm hr₀ hr₁ h₁.le)
  constructor
  · apply (div_le_div_iff₀ (hw r₀ hr₀) hp₀).mpr
    nlinarith
  · apply (div_lt_one hp₀).mpr
    nlinarith

/-- The derivative data used above follow from actual C² regularity including
radius zero. No derivative value or flux condition is assumed at the center. -/
theorem radial_ratio_antitone_of_c2_ode
    (w f : ℝ → ℝ)
    (hc : ContinuousOn w (Icc 0 1))
    (hC2 : ∀ r ∈ Ico 0 1, ContDiffAt ℝ 2 w r)
    (hf : AntitoneOn f (Ioo 0 1))
    (hODE : ∀ r ∈ Ioo 0 1, deriv (deriv w) r + deriv w r / r = -f r)
    (hb : w 1 = 0) :
    AntitoneOn (fun r => w r / (1 - r ^ 2)) (Ioo 0 1) := by
  have hc₁ : ContinuousOn (deriv w) (Ico 0 1) := by
    intro r hr
    exact ((hC2 r hr).derivWithin (by norm_num : (0 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
  have hd : ∀ r ∈ Ioo 0 1, HasDerivAt w (deriv w r) r := by
    intro r hr
    exact ((hC2 r ⟨hr.1.le, hr.2⟩).differentiableAt (by norm_num)).hasDerivAt
  have hd₁ : ∀ r ∈ Ioo 0 1, HasDerivAt (deriv w) (deriv (deriv w) r) r := by
    intro r hr
    exact (((hC2 r ⟨hr.1.le, hr.2⟩).derivWithin
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)).hasDerivAt
  exact radial_ratio_antitone_of_ode w (deriv w) (deriv (deriv w)) f hc hc₁ hd hd₁ hf hODE hb

end PlanarRadial

#print axioms PlanarRadial.radial_source_bound
#print axioms PlanarRadial.radial_derivative_quotient_monotone
#print axioms PlanarRadial.radial_boundary_tangent_bound
#print axioms PlanarRadial.radial_ratio_antitone_of_ode
#print axioms PlanarRadial.radial_ratio_consequence





#print axioms PlanarRadial.radial_ratio_antitone_of_c2_ode


