import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarPDE.LeastEnergy

/-- Compactness plus two genuine norming pairings gives norm attainment.
The adjoint is only required to be bounded; neither reflexivity nor a
uniform-convexity instance is assumed. -/
theorem compact_norm_attainment_of_norming_pairings
    {X Y G H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : X →L[ℝ] Y) (A : G →L[ℝ] H)
    (B : Y →L[ℝ] G →L[ℝ] ℝ) (C : X →L[ℝ] H →L[ℝ] ℝ)
    (hT : IsCompactOperator T) (hT0 : T ≠ 0)
    (hB : ∀ y g, |B y g| ≤ ‖y‖ * ‖g‖)
    (hC : ∀ x h, |C x h| ≤ ‖x‖ * ‖h‖)
    (hY : ∀ y : Y, y ≠ 0 → ∃ g : G, ‖g‖ = 1 ∧ B y g = ‖y‖)
    (hH : ∀ h : H, h ≠ 0 → ∃ x : X, ‖x‖ = 1 ∧ C x h = ‖h‖)
    (hadj : ∀ x g, B (T x) g = C x (A g)) :
    ∃ x : X, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  let K := closure (T '' closedBall (0 : X) 1)
  have hK : IsCompact K := hT.isCompact_closure_image_closedBall 1
  have hKne : K.Nonempty := ⟨T 0, subset_closure ⟨0, by simp, rfl⟩⟩
  obtain ⟨y,hy,hymax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hyle : ‖y‖ ≤ ‖T‖ := by
    apply closure_minimal (t := {z : Y | ‖z‖ ≤ ‖T‖}) ?_
      (isClosed_le continuous_norm continuous_const) hy
    rintro z ⟨x,hx,rfl⟩
    exact T.unit_le_opNorm x (mem_closedBall_zero_iff.mp hx)
  have hTy : ‖T‖ ≤ ‖y‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg y)
    intro x hx
    exact hymax (subset_closure ⟨x, by simpa only [mem_closedBall_zero_iff] using hx.le,rfl⟩)
  have hyn : ‖y‖ = ‖T‖ := le_antisymm hyle hTy
  have hy0 : y ≠ 0 := by
    intro hz
    have : ‖T‖ = 0 := by simpa only [hz,norm_zero] using hyn.symm
    exact hT0 (norm_eq_zero.mp this)
  obtain ⟨g,hgn,hgy⟩ := hY y hy0
  have hyA : ‖y‖ ≤ ‖A g‖ := by
    rw [←hgy]
    apply closure_minimal (t := {z : Y | B z g ≤ ‖A g‖}) ?_
      (isClosed_le ((B.flip g).continuous) continuous_const) hy
    rintro z ⟨x,hx,rfl⟩
    change B (T x) g ≤ ‖A g‖
    rw [hadj]
    exact (le_abs_self _).trans ((hC x (A g)).trans
      (by nlinarith [mem_closedBall_zero_iff.mp hx,norm_nonneg (A g)]))
  have hAg : A g ≠ 0 := by
    intro hz
    have : ‖y‖ ≤ 0 := by simpa only [hz,norm_zero] using hyA
    exact hy0 (norm_eq_zero.mp (le_antisymm this (norm_nonneg y)))
  obtain ⟨x,hxn,hxh⟩ := hH (A g) hAg
  refine ⟨x,hxn,le_antisymm (T.unit_le_opNorm x hxn.le) ?_⟩
  calc
    ‖T‖ = ‖y‖ := hyn.symm
    _ ≤ ‖A g‖ := hyA
    _ = B (T x) g := by rw [hadj,hxh]
    _ ≤ ‖T x‖ := (le_abs_self _).trans (by simpa only [hgn,mul_one] using hB (T x) g)

end PlanarPDE.LeastEnergy
