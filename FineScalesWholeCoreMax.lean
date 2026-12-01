import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

open Set Metric
open scoped Topology

namespace RadialPower.FineScales

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem whole_core_max_of_radial_decrease
    {f : E → ℝ} {c x₀ : E} {r R : ℝ}
    (hr : 0 < r) (_hrR : r ≤ R)
    (hf : ∀ x ∈ closedBall c R, DifferentiableAt ℝ f x)
    (hinner : IsMaxOn f (closedBall c r) x₀)
    (hradial : ∀ x : E, r ≤ ‖x - c‖ → ‖x - c‖ ≤ R →
      fderiv ℝ f x (x - c) < 0) :
    IsMaxOn f (closedBall c R) x₀ := by
  intro x hx
  have hxR : ‖x - c‖ ≤ R := by
    simpa only [mem_closedBall, dist_eq_norm] using hx
  by_cases hxr : ‖x - c‖ ≤ r
  · exact hinner (by
      simpa only [mem_closedBall, dist_eq_norm] using hxr)
  · have hrn : r < ‖x - c‖ := lt_of_not_ge hxr
    have hn : 0 < ‖x - c‖ := lt_trans hr hrn
    let a : ℝ := r / ‖x - c‖
    let γ : ℝ → E := fun t => c + t • (x - c)
    let g : ℝ → ℝ := fun t => f (γ t)
    have ha : 0 < a := div_pos hr hn
    have ha1 : a < 1 := by
      dsimp [a]
      exact (div_lt_one hn).2 hrn
    have hγsub (t : ℝ) : γ t - c = t • (x - c) := by
      dsimp [γ]
      abel
    have hnorm (t : ℝ) (ht : 0 ≤ t) :
        ‖γ t - c‖ = t * ‖x - c‖ := by
      rw [hγsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    have hbounds (t : ℝ) (ht : t ∈ Icc a 1) :
        r ≤ ‖γ t - c‖ ∧ ‖γ t - c‖ ≤ R := by
      have ht0 : 0 ≤ t := le_trans (le_of_lt ha) ht.1
      rw [hnorm t ht0]
      constructor
      · exact (div_le_iff₀ hn).mp ht.1
      · have htn : t * ‖x - c‖ ≤ ‖x - c‖ := by
          nlinarith [ht.2]
        exact le_trans htn hxR
    have hgderiv (t : ℝ) (ht : t ∈ Icc a 1) :
        HasDerivAt g (fderiv ℝ f (γ t) (x - c)) t := by
      have hγderiv : HasDerivAt γ (x - c) t := by
        simpa only [γ, id_eq, one_smul] using
          ((hasDerivAt_id t).smul_const (x - c)).const_add c
      have hγmem : γ t ∈ closedBall c R := by
        simpa only [mem_closedBall, dist_eq_norm] using (hbounds t ht).2
      exact (hf (γ t) hγmem).hasFDerivAt.comp_hasDerivAt t hγderiv
    have hgcont : ContinuousOn g (Icc a 1) := by
      intro t ht
      exact (hgderiv t ht).continuousAt.continuousWithinAt
    have hgneg : ∀ t ∈ interior (Icc a 1), deriv g t < 0 := by
      intro t ht
      rw [interior_Icc] at ht
      have htI : t ∈ Icc a 1 :=
        ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have ht0 : 0 < t := lt_trans ha ht.1
      have hneg := hradial (γ t) (hbounds t htI).1 (hbounds t htI).2
      rw [hγsub, map_smul, smul_eq_mul] at hneg
      have hdneg : fderiv ℝ f (γ t) (x - c) < 0 := by
        nlinarith
      rw [(hgderiv t htI).deriv]
      exact hdneg
    have hanti : StrictAntiOn g (Icc a 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc a 1) hgcont hgneg
    have hga : g 1 < g a :=
      hanti ⟨le_refl a, le_of_lt ha1⟩
        ⟨le_of_lt ha1, le_refl 1⟩ ha1
    have hγone : γ 1 = x := by
      dsimp [γ]
      simp only [one_smul]
      abel
    have hγa : γ a ∈ closedBall c r := by
      have hna : ‖γ a - c‖ = r := by
        rw [hnorm a (le_of_lt ha)]
        dsimp [a]
        exact div_mul_cancel₀ r (ne_of_gt hn)
      simpa only [mem_closedBall, dist_eq_norm, hna] using le_refl r
    have hfx : f x ≤ f (γ a) := by
      have : f x < f (γ a) := by
        simpa only [g, hγone] using hga
      exact le_of_lt this
    exact le_trans hfx (hinner hγa)

end RadialPower.FineScales
