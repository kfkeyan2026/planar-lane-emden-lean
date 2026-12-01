import SharpClosedDomainFullHolderBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set
open scoped NNReal ENNReal ContDiff

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis.Schauder ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actualC2HolderBound_jet_gauge_le
    {α : ℝ≥0} {S : Set E} {u : E → ℝ} {A : ℝ}
    (hS : UniqueDiffOn ℝ S) (hA : 0 ≤ A)
    (hu : ActualC2HolderBound (α : ℝ) S u A)
    {n : ℕ} (hn : n ≤ 2) :
    eHolderGauge α
        (fun x : S => iteratedFDerivWithin ℝ n u S x) ≤
      ENNReal.ofReal (2 * A) := by
  have hj := hu.iterated_jets hS
  have hh : HolderWith (Real.toNNReal A) α
      (fun x : S => iteratedFDerivWithin ℝ n u S x) := by
    intro x y
    rw [edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
    change ENNReal.ofReal
        (dist (iteratedFDerivWithin ℝ n u S x)
          (iteratedFDerivWithin ℝ n u S y)) ≤
      ENNReal.ofReal A * ENNReal.ofReal (dist x y ^ (α : ℝ))
    rw [← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    simpa only [dist_eq_norm, Subtype.dist_eq] using
      hj.2 x x.2 y y.2 n hn
  have hs : eSupNormOn univ
      (fun x : S => iteratedFDerivWithin ℝ n u S x) ≤
      ENNReal.ofReal A := by
    rw [eSupNormOn_le]
    intro x _
    exact ENNReal.ofReal_le_ofReal (hj.1 x x.2 n hn)
  have ht : eHolderNorm α
      (fun x : S => iteratedFDerivWithin ℝ n u S x) ≤
      ENNReal.ofReal A := hh.eHolderNorm_le
  unfold eHolderGauge
  have hadd := add_le_add hs ht
  rw [← ENNReal.ofReal_add hA hA] at hadd
  simpa only [two_mul] using hadd

theorem actualC2HolderBound_jet_norm_le
    {α : ℝ≥0} {S : Set E} {u : E → ℝ} {A : ℝ}
    (hS : UniqueDiffOn ℝ S) (hA : 0 ≤ A)
    (hu : ActualC2HolderBound (α : ℝ) S u A)
    {n : ℕ} (hn : n ≤ 2)
    (H : BoundedHolderSpace
      (X := S)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) α)
    (hH : ∀ x : S, H x = iteratedFDerivWithin ℝ n u S x) :
    ‖H‖ ≤ 2 * A := by
  rw [norm_boundedHolderSpace_eq]
  have heq : boundedHolderSpaceFun H =
      (fun x : S => iteratedFDerivWithin ℝ n u S x) :=
    funext hH
  rw [heq]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (actualC2HolderBound_jet_gauge_le hS hA hu hn)
  have h2A : 0 ≤ 2 * A := by positivity
  simpa only [ENNReal.toReal_ofReal h2A] using h

end RadialPower.SharpSchauder
