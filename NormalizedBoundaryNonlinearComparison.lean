import NormalizedBoundaryStripBarrier
import CoreGlobalMeanValueCalculus

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.NormalizedBoundary

open RadialPower.CoreGlobal

theorem power_difference_coefficients {p q M : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hM : 0 ≤ M) {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : u₁ ∈ Icc 0 M) (hu₂ : u₂ ∈ Icc 0 M)
    (hv₁ : v₁ ∈ Icc 0 M) (hv₂ : v₂ ∈ Icc 0 M) :
    let a := meanValuePotential p v₁ (v₂ - v₁)
    let b := meanValuePotential q u₁ (u₂ - u₁)
    0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ p * M ^ (p - 1) + q * M ^ (q - 1) ∧
      a * (v₂ - v₁) = v₂ ^ p - v₁ ^ p ∧
      b * (u₂ - u₁) = u₂ ^ q - u₁ ^ q := by
  dsimp only
  refine ⟨meanValuePotential_nonneg hp _ _, meanValuePotential_nonneg hq _ _, ?_, ?_, ?_⟩
  · apply meanValuePotential_pair_le hp hq
    intro t ht
    have hc (x y : ℝ) (hx : x ∈ Icc 0 M) (hy : y ∈ Icc 0 M) :
        max (x + t * (y - x)) 0 ≤ M := by
      apply max_le
      · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hy.2),
          mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.2)]
      · exact hM
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_max_right _ _) (hc v₁ v₂ hv₁ hv₂) (by linarith))
        (by linarith))
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_max_right _ _) (hc u₁ u₂ hu₁ hu₂) (by linarith))
        (by linarith))
  · simpa only [add_sub_cancel, max_eq_left hv₂.1, max_eq_left hv₁.1] using
      meanValuePotential_mul hp v₁ (v₂ - v₁)
  · simpa only [add_sub_cancel, max_eq_left hu₂.1, max_eq_left hu₁.1] using
      meanValuePotential_mul hq u₁ (u₂ - u₁)

/-- Actual nonlinear cooperative comparison: the coefficients are the genuine
positive-power secant integrals, not additional linearized equation inputs. -/
theorem lane_emden_comparison_in_strip
    {D : Set Plane} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {u₁ u₂ v₁ v₂ : Plane → ℝ} {p q M : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hM : 0 ≤ M)
    {e : Plane} {c h : ℝ} (he : ‖e‖ = 1) (hh : 0 < h)
    (hsmall : (p * M ^ (p - 1) + q * M ^ (q - 1)) * h ^ 2 < 1)
    (hstrip : ∀ x ∈ closure D, |⟪e, x⟫_ℝ - c| ≤ h)
    (hu₁ : ContinuousOn u₁ (closure D)) (hu₂ : ContinuousOn u₂ (closure D))
    (hv₁ : ContinuousOn v₁ (closure D)) (hv₂ : ContinuousOn v₂ (closure D))
    (hu₁2 : ∀ x ∈ D, ContDiffAt ℝ 2 u₁ x)
    (hu₂2 : ∀ x ∈ D, ContDiffAt ℝ 2 u₂ x)
    (hv₁2 : ∀ x ∈ D, ContDiffAt ℝ 2 v₁ x)
    (hv₂2 : ∀ x ∈ D, ContDiffAt ℝ 2 v₂ x)
    (hvalues : ∀ x ∈ D, u₁ x ∈ Icc 0 M ∧ u₂ x ∈ Icc 0 M ∧
      v₁ x ∈ Icc 0 M ∧ v₂ x ∈ Icc 0 M)
    (heq₁ : ∀ x ∈ D, -Laplacian.laplacian u₁ x = (v₁ x) ^ p ∧
      -Laplacian.laplacian v₁ x = (u₁ x) ^ q)
    (heq₂ : ∀ x ∈ D, -Laplacian.laplacian u₂ x = (v₂ x) ^ p ∧
      -Laplacian.laplacian v₂ x = (u₂ x) ^ q)
    (hboundary : ∀ x ∈ frontier D, u₁ x ≤ u₂ x ∧ v₁ x ≤ v₂ x) :
    ∀ x ∈ closure D, u₁ x ≤ u₂ x ∧ v₁ x ≤ v₂ x := by
  let a : Plane → ℝ := fun x => meanValuePotential p (v₁ x) (v₂ x - v₁ x)
  let b : Plane → ℝ := fun x => meanValuePotential q (u₁ x) (u₂ x - u₁ x)
  let C := p * M ^ (p - 1) + q * M ^ (q - 1)
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (by linarith) (Real.rpow_nonneg hM _))
    (mul_nonneg (by linarith) (Real.rpow_nonneg hM _))
  have hc (x : Plane) (hx : x ∈ D) :
      0 ≤ a x ∧ 0 ≤ b x ∧ a x + b x ≤ C ∧
        a x * (v₂ x - v₁ x) = (v₂ x) ^ p - (v₁ x) ^ p ∧
        b x * (u₂ x - u₁ x) = (u₂ x) ^ q - (u₁ x) ^ q :=
    power_difference_coefficients hp hq hM (hvalues x hx).1 (hvalues x hx).2.1
      (hvalues x hx).2.2.1 (hvalues x hx).2.2.2
  have hU (x : Plane) (hx : x ∈ D) :
      a x * (v₂ x - v₁ x) ≤ -Laplacian.laplacian (fun y => u₂ y - u₁ y) x := by
    rw [(hc x hx).2.2.2.1]
    have hl := (hu₂2 x hx).laplacian_sub (hu₁2 x hx)
    change Laplacian.laplacian (fun y => u₂ y - u₁ y) x = _ at hl
    rw [hl]
    linarith [(heq₁ x hx).1, (heq₂ x hx).1]
  have hV (x : Plane) (hx : x ∈ D) :
      b x * (u₂ x - u₁ x) ≤ -Laplacian.laplacian (fun y => v₂ y - v₁ y) x := by
    rw [(hc x hx).2.2.2.2]
    have hl := (hv₂2 x hx).laplacian_sub (hv₁2 x hx)
    change Laplacian.laplacian (fun y => v₂ y - v₁ y) x = _ at hl
    rw [hl]
    linarith [(heq₁ x hx).2, (heq₂ x hx).2]
  have hout := coupled_nonnegative_in_strip hD hbD he hh hC hsmall hstrip
    (hu₂.sub hu₁) (hv₂.sub hv₁) (fun x hx => (hu₂2 x hx).sub (hu₁2 x hx))
    (fun x hx => (hv₂2 x hx).sub (hv₁2 x hx))
    (a := a) (b := b)
    (fun x hx => ⟨(hc x hx).1, by linarith [(hc x hx).2.1, (hc x hx).2.2.1]⟩)
    (fun x hx => ⟨(hc x hx).2.1, by linarith [(hc x hx).1, (hc x hx).2.2.1]⟩)
    hU hV (fun x hx => ⟨sub_nonneg.mpr (hboundary x hx).1,
      sub_nonneg.mpr (hboundary x hx).2⟩)
  intro x hx
  exact ⟨sub_nonneg.mp (hout x hx).1, sub_nonneg.mp (hout x hx).2⟩

end PlanarPDE.NormalizedBoundary
