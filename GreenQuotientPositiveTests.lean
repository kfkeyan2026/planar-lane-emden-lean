import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace PlanarPDE.GreenQuotient

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem continuous_nonneg_of_smooth_nonnegative_tests {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} (hu : Continuous u)
    (htest : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in Ω, φ x * u x) :
    ∀ x ∈ Ω, 0 ≤ u x := by
  intro x hx
  by_contra h
  have hux : u x < 0 := lt_of_not_ge h
  have hopen : IsOpen {y : E | u y < 0} :=
    isOpen_lt hu continuous_const
  have hnhds : Ω ∩ {y : E | u y < 0} ∈ nhds x :=
    (hΩ.inter hopen).mem_nhds ⟨hx, hux⟩
  obtain ⟨φ, hφsub, hφcomp, hφsmooth, hφrange, hφx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hnhds
  have hφnonneg : ∀ y, 0 ≤ φ y := by
    intro y
    exact (hφrange ⟨y, rfl⟩).1
  have hφzero : ∀ y, y ∉ tsupport φ → φ y = 0 := by
    intro y hy
    by_contra hn
    exact hy (subset_closure hn)
  let g : E → ℝ := fun y => -(φ y * u y)
  have hgcont : Continuous g :=
    (hφsmooth.continuous.mul hu).neg
  have hgcomp : HasCompactSupport g := by
    dsimp only [g]
    apply HasCompactSupport.neg
    apply HasCompactSupport.mul_right
    exact hφcomp
  have hgnonneg : 0 ≤ g := by
    intro y
    change 0 ≤ -(φ y * u y)
    by_cases hy : y ∈ tsupport φ
    · exact neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (hφnonneg y)
          (le_of_lt (hφsub hy).2))
    · simp [hφzero y hy]
  have hgxpos : 0 < g x := by
    simpa [g, hφx] using neg_pos.mpr hux
  have hgpos : 0 < ∫ y, g y :=
    hgcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      hgcomp hgnonneg (ne_of_gt hgxpos)
  have hgsub : Function.support g ⊆ Ω := by
    intro y hy
    by_cases hmem : y ∈ tsupport φ
    · exact (hφsub hmem).1
    · have hz : g y = 0 := by
        simp [g, hφzero y hmem]
      exact (hy hz).elim
  have hgzero : ∀ y, y ∉ Ω → g y = 0 := by
    intro y hy
    by_contra hn
    exact hy (hgsub hn)
  have heq : (∫ y, g y) = ∫ y in Ω, g y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hgzero).symm
  have hneg : (∫ y in Ω, g y) = -(∫ y in Ω, φ y * u y) := by
    dsimp only [g]
    rw [integral_neg]
  have hpair : 0 ≤ ∫ y in Ω, φ y * u y :=
    htest φ hφsmooth hφcomp (fun y hy => (hφsub hy).1) hφnonneg
  rw [heq, hneg] at hgpos
  exact (not_lt_of_ge (neg_nonpos.mpr hpair)) hgpos

end PlanarPDE.GreenQuotient
