import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 3000000

open Filter
open scoped Topology

namespace RadialPower.ProjectedLinear

noncomputable section

theorem scalar_C4_regraph {u v : ℝ → ℝ} {c : ℝ}
    (hu : ContDiffAt ℝ 4 u c) (hv : ContDiffAt ℝ 4 v c)
    (hdu : deriv u c ≠ 0) :
    ∃ (g τ : ℝ → ℝ),
      ContDiffAt ℝ 4 g (u c) ∧ ContDiffAt ℝ 4 τ (u c) ∧
      τ (u c) = c ∧ g (u c) = v c ∧
      HasDerivAt g (deriv v c / deriv u c) (u c) ∧
      (∀ s, g s = v (τ s)) ∧
      (∀ᶠ t in 𝓝 c, τ (u t) = t) ∧
      (∀ᶠ s in 𝓝 (u c), u (τ s) = s) ∧
      (∀ᶠ t in 𝓝 c, g (u t) = v t) := by
  have hn : (4 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hs : HasStrictDerivAt u (deriv u c) c :=
    hu.hasStrictDerivAt hn
  let τ : ℝ → ℝ := hs.localInverse u (deriv u c) c hdu
  have hτ : ContDiffAt ℝ 4 τ (u c) := by
    exact hu.to_localInverse
      (hs.hasStrictFDerivAt_equiv hdu).hasFDerivAt hn
  have hleft : ∀ᶠ t in 𝓝 c, τ (u t) = t :=
    hs.eventually_left_inverse hdu
  have hright : ∀ᶠ s in 𝓝 (u c), u (τ s) = s :=
    hs.eventually_right_inverse hdu
  have hτc : τ (u c) = c :=
    hleft.self_of_nhds
  have hτd : HasDerivAt τ (deriv u c)⁻¹ (u c) :=
    (hs.to_localInverse hdu).hasDerivAt
  let g : ℝ → ℝ := fun s => v (τ s)
  have hvτ : ContDiffAt ℝ 4 v (τ (u c)) := by
    rw [hτc]
    exact hv
  have hg : ContDiffAt ℝ 4 g (u c) :=
    hvτ.comp (u c) hτ
  have hvd : HasDerivAt v (deriv v c) (τ (u c)) := by
    rw [hτc]
    exact (hv.hasStrictDerivAt hn).hasDerivAt
  have hgd : HasDerivAt g (deriv v c / deriv u c) (u c) := by
    simpa only [g, Function.comp_def, div_eq_mul_inv] using
      hvd.comp (u c) hτd
  have hgc : g (u c) = v c := by
    change v (τ (u c)) = v c
    rw [hτc]
  have hgraph : ∀ᶠ t in 𝓝 c, g (u t) = v t := by
    filter_upwards [hleft] with t ht
    change v (τ (u t)) = v t
    rw [ht]
  exact ⟨g, τ, hg, hτ, hτc, hgc, hgd, fun _ => rfl,
    hleft, hright, hgraph⟩

theorem scalar_C4_zero_slope_regraph {u v : ℝ → ℝ} {c : ℝ}
    (hu : ContDiffAt ℝ 4 u c) (hv : ContDiffAt ℝ 4 v c)
    (hdu : deriv u c ≠ 0)
    (hdv : deriv v c = 0) (hv0 : v c = 0) :
    ∃ g : ℝ → ℝ,
      ContDiffAt ℝ 4 g (u c) ∧
      g (u c) = 0 ∧
      deriv g (u c) = 0 ∧
      (∀ᶠ t in 𝓝 c, g (u t) = v t) := by
  rcases scalar_C4_regraph hu hv hdu with
    ⟨g, _, hg, _, _, hgc, hgd, _, _, _, hgraph⟩
  refine ⟨g, hg, hgc.trans hv0, ?_, hgraph⟩
  simpa only [hdv, zero_div] using hgd.deriv

end

end RadialPower.ProjectedLinear
