import SharpSmallPrincipalDiskInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology NNReal ContDiff
namespace RadialPower.SharpSchauder

/-- Actual equality on a half-neighborhood transfers both closed-boundary
jets and their two-point Holder estimate to the original representative. -/
theorem halfDisk_local_holder_transfer {α : ℝ≥0} {s t C : ℝ}
    (hst : s < t) (hs2 : s ≤ 2) {u v : ℂ → ℝ}
    (he : EqOn v u (ball (0:ℂ) t ∩ {z : ℂ | 0 ≤ z.im}))
    (hvC : ∀ z ∈ flatHalfDisk 2, ContDiffWithinAt ℝ 2 v {z : ℂ | 0 ≤ z.im} z)
    (hvB : ∀ z ∈ flatHalfDisk 2, |v z| + ‖fderivWithin ℝ v {z : ℂ | 0 ≤ z.im} z‖ +
      ‖iteratedFDerivWithin ℝ 2 v {z : ℂ | 0 ≤ z.im} z‖ ≤ C)
    (hvH : ∀ x ∈ flatHalfDisk 2, ∀ y ∈ flatHalfDisk 2,
      ‖iteratedFDerivWithin ℝ 2 v {z : ℂ | 0 ≤ z.im} x -
        iteratedFDerivWithin ℝ 2 v {z : ℂ | 0 ≤ z.im} y‖ ≤ C*‖x-y‖^(α:ℝ)) :
    (∀ z ∈ flatHalfDisk s, ContDiffWithinAt ℝ 2 u {z : ℂ | 0 ≤ z.im} z) ∧
    (∀ z ∈ flatHalfDisk s, |u z| + ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z‖ +
      ‖iteratedFDerivWithin ℝ 2 u {z : ℂ | 0 ≤ z.im} z‖ ≤ C) ∧
    (∀ x ∈ flatHalfDisk s, ∀ y ∈ flatHalfDisk s,
      ‖iteratedFDerivWithin ℝ 2 u {z : ℂ | 0 ≤ z.im} x -
        iteratedFDerivWithin ℝ 2 u {z : ℂ | 0 ≤ z.im} y‖ ≤ C*‖x-y‖^(α:ℝ)) := by
  have hsub : flatHalfDisk s ⊆ flatHalfDisk 2 := fun z hz => ⟨hz.1.trans hs2,hz.2⟩
  have hball {z : ℂ} (hz : z ∈ flatHalfDisk s) : z ∈ ball (0:ℂ) t :=
    mem_ball_zero_iff.mpr (hz.1.trans_lt hst)
  have hev (z : ℂ) (hz : z ∈ flatHalfDisk s) :
      v =ᶠ[𝓝[{z : ℂ | 0 ≤ z.im}] z] u := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hball hz)),
      self_mem_nhdsWithin] with y hy hyH
    exact he ⟨hy,hyH⟩
  have hvalue (z : ℂ) (hz : z ∈ flatHalfDisk s) : v z=u z := he ⟨hball hz,hz.2⟩
  have hfirst (z : ℂ) (hz : z ∈ flatHalfDisk s) := (hev z hz).fderivWithin_eq (hvalue z hz) (𝕜:=ℝ)
  have hsecond (z : ℂ) (hz : z ∈ flatHalfDisk s) :=
    (hev z hz).iteratedFDerivWithin_eq (hvalue z hz) 2 (𝕜:=ℝ)
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact (hvC z (hsub hz)).congr_of_eventuallyEq (hev z hz).symm (hvalue z hz).symm
  · intro z hz
    rw [←hvalue z hz,←hfirst z hz,←hsecond z hz]
    exact hvB z (hsub hz)
  · intro x hx y hy
    rw [←hsecond x hx,←hsecond y hy]
    exact hvH x (hsub hx) y (hsub hy)

end RadialPower.SharpSchauder
