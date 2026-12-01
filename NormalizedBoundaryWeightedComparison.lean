import NormalizedBoundaryNonlinearComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.NormalizedBoundary
open RadialPower.CoreGlobal

/-- The one-sided comparison needed after planar inversion. The source weight
may increase under reflection; this produces a favorable, proved remainder. -/
theorem weighted_lane_emden_comparison_in_strip
    {D : Set Plane} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {u₁ u₂ v₁ v₂ k₁ k₂ : Plane → ℝ} {p q M K : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {e : Plane} {c h : ℝ} (he : ‖e‖ = 1) (hh : 0 < h)
    (hsmall : (K * (p * M ^ (p - 1) + q * M ^ (q - 1))) * h ^ 2 < 1)
    (hstrip : ∀ x ∈ closure D, |⟪e, x⟫_ℝ - c| ≤ h)
    (hu₁ : ContinuousOn u₁ (closure D)) (hu₂ : ContinuousOn u₂ (closure D))
    (hv₁ : ContinuousOn v₁ (closure D)) (hv₂ : ContinuousOn v₂ (closure D))
    (hu₁2 : ∀ x ∈ D, ContDiffAt ℝ 2 u₁ x)
    (hu₂2 : ∀ x ∈ D, ContDiffAt ℝ 2 u₂ x)
    (hv₁2 : ∀ x ∈ D, ContDiffAt ℝ 2 v₁ x)
    (hv₂2 : ∀ x ∈ D, ContDiffAt ℝ 2 v₂ x)
    (hvalues : ∀ x ∈ D, u₁ x ∈ Icc 0 M ∧ u₂ x ∈ Icc 0 M ∧
      v₁ x ∈ Icc 0 M ∧ v₂ x ∈ Icc 0 M)
    (hweights : ∀ x ∈ D, 0 ≤ k₁ x ∧ k₁ x ≤ k₂ x ∧ k₂ x ≤ K)
    (heq₁ : ∀ x ∈ D, -Laplacian.laplacian u₁ x = k₁ x * (v₁ x) ^ p ∧
      -Laplacian.laplacian v₁ x = k₁ x * (u₁ x) ^ q)
    (heq₂ : ∀ x ∈ D, -Laplacian.laplacian u₂ x = k₂ x * (v₂ x) ^ p ∧
      -Laplacian.laplacian v₂ x = k₂ x * (u₂ x) ^ q)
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
  have hk₂ (x : Plane) (hx : x ∈ D) : 0 ≤ k₂ x :=
    (hweights x hx).1.trans (hweights x hx).2.1
  have haB (x : Plane) (hx : x ∈ D) :
      0 ≤ k₂ x * a x ∧ k₂ x * a x ≤ K * C := by
    refine ⟨mul_nonneg (hk₂ x hx) (hc x hx).1, ?_⟩
    apply mul_le_mul (hweights x hx).2.2 ?_ (hc x hx).1 hK
    linarith [(hc x hx).2.1, (hc x hx).2.2.1]
  have hbB (x : Plane) (hx : x ∈ D) :
      0 ≤ k₂ x * b x ∧ k₂ x * b x ≤ K * C := by
    refine ⟨mul_nonneg (hk₂ x hx) (hc x hx).2.1, ?_⟩
    apply mul_le_mul (hweights x hx).2.2 ?_ (hc x hx).2.1 hK
    linarith [(hc x hx).1, (hc x hx).2.2.1]
  have hU (x : Plane) (hx : x ∈ D) :
      (k₂ x * a x) * (v₂ x - v₁ x) ≤
        -Laplacian.laplacian (fun y => u₂ y - u₁ y) x := by
    rw [mul_assoc, (hc x hx).2.2.2.1]
    have hl := (hu₂2 x hx).laplacian_sub (hu₁2 x hx)
    change Laplacian.laplacian (fun y => u₂ y - u₁ y) x = _ at hl
    rw [hl]
    have hpos := mul_nonneg (sub_nonneg.mpr (hweights x hx).2.1)
      (Real.rpow_nonneg (hvalues x hx).2.2.1.1 p)
    nlinarith [(heq₁ x hx).1, (heq₂ x hx).1]
  have hV (x : Plane) (hx : x ∈ D) :
      (k₂ x * b x) * (u₂ x - u₁ x) ≤
        -Laplacian.laplacian (fun y => v₂ y - v₁ y) x := by
    rw [mul_assoc, (hc x hx).2.2.2.2]
    have hl := (hv₂2 x hx).laplacian_sub (hv₁2 x hx)
    change Laplacian.laplacian (fun y => v₂ y - v₁ y) x = _ at hl
    rw [hl]
    have hpos := mul_nonneg (sub_nonneg.mpr (hweights x hx).2.1)
      (Real.rpow_nonneg (hvalues x hx).1.1 q)
    nlinarith [(heq₁ x hx).2, (heq₂ x hx).2]
  have hout := coupled_nonnegative_in_strip hD hbD he hh (mul_nonneg hK hC) hsmall
    hstrip (hu₂.sub hu₁) (hv₂.sub hv₁)
    (fun x hx => (hu₂2 x hx).sub (hu₁2 x hx))
    (fun x hx => (hv₂2 x hx).sub (hv₁2 x hx)) haB hbB hU hV
    (fun x hx => ⟨sub_nonneg.mpr (hboundary x hx).1, sub_nonneg.mpr (hboundary x hx).2⟩)
  intro x hx
  exact ⟨sub_nonneg.mp (hout x hx).1, sub_nonneg.mp (hout x hx).2⟩

end PlanarPDE.NormalizedBoundary
