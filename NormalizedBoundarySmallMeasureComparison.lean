import NormalizedBoundarySmallSetBarrier
import NormalizedBoundaryCooperativeComparison
import SharpDiskGeometry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Actual small-measure cooperative comparison, using the indicator-source
Dirichlet potential in a fixed smooth ambient domain. The compared open set
itself has no regularity or connectedness assumption. -/
theorem cooperative_small_measure_comparison (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set Plane, IsOpen A → A ⊆ D.region →
      volume.real A ≤ δ → ∀ u v a b : Plane → ℝ,
      ContinuousOn u (closure A) → ContinuousOn v (closure A) →
      (∀ x ∈ A, ContDiffAt ℝ 2 u x) → (∀ x ∈ A, ContDiffAt ℝ 2 v x) →
      (∀ x ∈ A, 0 ≤ a x ∧ a x ≤ K) → (∀ x ∈ A, 0 ≤ b x ∧ b x ≤ K) →
      (∀ x ∈ A, a x * v x ≤ -Laplacian.laplacian u x) →
      (∀ x ∈ A, b x * u x ≤ -Laplacian.laplacian v x) →
      (∀ x ∈ frontier A, 0 ≤ u x ∧ 0 ≤ v x) →
      ∀ x ∈ closure A, 0 ≤ u x ∧ 0 ≤ v x := by
  obtain ⟨C, hC, hbar⟩ := indicator_green_local_barrier D hg
  let t : ℝ := 1 / (2 * C * (K + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t ^ 2, sq_pos_of_pos ht, ?_⟩
  intro A hA hAD hvol u v a b hu hv hu2 hv2 ha hb hEqU hEqV hfront
  obtain ⟨τ, hτ, hτ2, hτeq, hτnonneg, hτbound⟩ := hbar A hA hAD
  have hAsub := closure_mono hAD
  have hroot : Real.sqrt (volume.real A) ≤ t := by
    have hh := Real.sqrt_le_sqrt hvol
    rwa [Real.sqrt_sq ht.le] at hh
  have hbudget : (2 * (K + 1)) * (C * t) = 1 := by
    dsimp [t]
    have hkp : K + 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp
  let B : Plane → ℝ := fun x => 1 + (2 * (K + 1)) * τ x
  have hBpos (x : Plane) (hx : x ∈ closure A) : 0 < B x := by
    have hn := hτnonneg x (hAsub hx)
    dsimp [B]
    positivity
  have hBbound (x : Plane) (hx : x ∈ closure A) : B x ≤ 2 := by
    have htB := (hτbound x (hAsub hx)).trans (mul_le_mul_of_nonneg_left hroot hC.le)
    have hk := mul_le_mul_of_nonneg_left htB (show 0 ≤ 2 * (K + 1) by positivity)
    rw [hbudget] at hk
    dsimp [B]
    linarith
  have hB2 (x : Plane) (hx : x ∈ A) : ContDiffAt ℝ 2 B x :=
    contDiffAt_const.add (contDiffAt_const.mul ((hτ2 x hx).contDiffAt (hA.mem_nhds hx)))
  have hBlap (x : Plane) (hx : x ∈ A) :
      -Laplacian.laplacian B x = 2 * (K + 1) := by
    have hc : ContDiffAt ℝ 2 τ x := (hτ2 x hx).contDiffAt (hA.mem_nhds hx)
    have hs : ContDiffAt ℝ 2 (fun y => (2 * (K + 1)) * τ y) x := contDiffAt_const.mul hc
    change -Laplacian.laplacian ((fun _ : Plane => (1 : ℝ)) +
      (fun y => (2 * (K + 1)) * τ y)) x = _
    rw [ContDiffAt.laplacian_add contDiffAt_const hs, laplacian_const]
    have hscale : Laplacian.laplacian (fun y => (2 * (K + 1)) * τ y) x =
        (2 * (K + 1)) * Laplacian.laplacian τ x :=
      InnerProductSpace.laplacian_smul (2 * (K + 1)) hc
    rw [hscale]
    simp only [Pi.zero_apply, zero_add]
    nlinarith [hτeq x hx]
  have hsuper (f : Plane → ℝ) (hf : ∀ x ∈ A, 0 ≤ f x ∧ f x ≤ K)
      (x : Plane) (hx : x ∈ A) :
      0 < -Laplacian.laplacian B x - f x * B x := by
    rw [hBlap x hx]
    have hm := mul_le_mul (hf x hx).2 (hBbound x (subset_closure hx))
      (hBpos x (subset_closure hx)).le hK
    linarith
  exact coupled_nonnegative_of_positive_supersolution hA
    (D.compact.isBounded.subset (hAD.trans subset_closure)) hu hv
    (continuous_const.add (continuous_const.mul hτ)).continuousOn hu2 hv2 hB2 hBpos
    (fun x hx => (ha x hx).1) (fun x hx => (hb x hx).1)
    (hsuper a ha) (hsuper b hb) hEqU hEqV hfront

def CooperativeMaximumProperty (A : Set Plane) (K : ℝ) : Prop :=
  ∀ u v a b : Plane → ℝ,
    ContinuousOn u (closure A) → ContinuousOn v (closure A) →
    (∀ x ∈ A, ContDiffAt ℝ 2 u x) → (∀ x ∈ A, ContDiffAt ℝ 2 v x) →
    (∀ x ∈ A, 0 ≤ a x ∧ a x ≤ K) → (∀ x ∈ A, 0 ≤ b x ∧ b x ≤ K) →
    (∀ x ∈ A, a x * v x ≤ -Laplacian.laplacian u x) →
    (∀ x ∈ A, b x * u x ≤ -Laplacian.laplacian v x) →
    (∀ x ∈ frontier A, 0 ≤ u x ∧ 0 ≤ v x) →
    ∀ x ∈ closure A, 0 ≤ u x ∧ 0 ≤ v x

/-- The smooth ambient disk is chosen internally. No boundary regularity is
required for the original bounded region or for the compared open subset. -/
theorem cooperative_small_measure_in_bounded_region {Ω : Set Plane}
    (hbΩ : Bornology.IsBounded Ω) {K : ℝ} (hK : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set Plane, IsOpen A → A ⊆ Ω →
      volume.real A ≤ δ → CooperativeMaximumProperty A K := by
  obtain ⟨R, hR, hΩR⟩ := hbΩ.subset_ball_lt 0 (0 : Plane)
  let D : Domain := {
    region := Metric.ball (0 : Plane) R
    isOpen := Metric.isOpen_ball
    compact := by rw [closure_ball (0 : Plane) hR.ne']; exact isCompact_closedBall _ _
    nonempty := ⟨0, Metric.mem_ball_self hR⟩ }
  obtain ⟨δ, hδ, hcmp⟩ := cooperative_small_measure_comparison D
    (RadialPower.SharpSchauder.actual_disk_C4_graph R hR) hK
  refine ⟨δ, hδ, ?_⟩
  intro A hA hAO hvol
  exact hcmp A hA (hAO.trans hΩR) hvol

end PlanarPDE.NormalizedBoundary
