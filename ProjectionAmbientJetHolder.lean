import Mathlib
import ProjectionIdentityCoeff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Metric Convex
open scoped Topology ContDiff

namespace RadialPower.ProjectionWeak

private theorem ball_distance_holder
    (c : Plane) (R α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {x y : Plane}
    (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R) :
    dist x y ≤ max 1 (2 * R) * dist x y ^ α := by
  have hxR : dist x c ≤ R := mem_closedBall.mp hx
  have hyR : dist c y ≤ R := by
    rw [dist_comm]
    exact mem_closedBall.mp hy
  have hdist : dist x y ≤ 2 * R := by
    calc
      dist x y ≤ dist x c + dist c y := dist_triangle x c y
      _ ≤ 2 * R := by linarith
  by_cases hsmall : dist x y ≤ 1
  · have hpow : dist x y ≤ dist x y ^ α := by
      simpa using
        Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hsmall hα hα1
    have hpnonneg : 0 ≤ dist x y ^ α :=
      Real.rpow_nonneg dist_nonneg α
    have hC : 1 ≤ max 1 (2 * R) := le_max_left _ _
    exact hpow.trans (by nlinarith)
  · have hp : 1 ≤ dist x y ^ α :=
      Real.one_le_rpow (le_of_not_ge hsmall) hα
    have hCnonneg : 0 ≤ max 1 (2 * R) := by
      have hC : 1 ≤ max 1 (2 * R) := le_max_left _ _
      linarith
    exact (hdist.trans (le_max_right _ _)).trans (by nlinarith)

theorem ambient_jet_holder
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : Plane) (R : ℝ) (hR : 0 < R)
    (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Plane → F), ContDiff ℝ 3 f →
      ∀ (M : ℝ), 0 ≤ M →
        (∀ x ∈ closedBall c R, ∀ n : ℕ, n ≤ 3 →
          ‖iteratedFDeriv ℝ n f x‖ ≤ M) →
        ∀ n : ℕ, n ≤ 2 →
          (∀ x ∈ closedBall c R,
            ‖iteratedFDeriv ℝ n f x‖ ≤ C * M) ∧
          (∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R,
            ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ ≤
              C * M * dist x y ^ α) := by
  refine ⟨max 1 (2 * R), ?_, ?_⟩
  · have hmax : 2 * R ≤ max 1 (2 * R) := le_max_right _ _
    linarith
  · intro f hf M hM hbound n hn
    have hC : 1 ≤ max 1 (2 * R) := le_max_left _ _
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
      ContDiff.differentiable_iteratedFDeriv
        (by exact_mod_cast (show n < 3 by omega)) hf
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (hbound x hx n (by omega)).trans (by nlinarith)
    · intro x hx y hy
      have hderiv :
          ∀ z ∈ closedBall c R,
            ‖fderiv ℝ (iteratedFDeriv ℝ n f) z‖ ≤ M := by
        intro z hz
        rw [norm_fderiv_iteratedFDeriv]
        exact hbound z hz (n + 1) (by omega)
      have hlinear :
          ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ ≤
            M * dist x y := by
        have hmvt :=
          norm_image_sub_le_of_norm_fderiv_le
            (fun z _hz => hdiff z) hderiv
            (convex_closedBall c R) hy hx
        simpa only [dist_eq_norm] using hmvt
      have hgeometry :=
        ball_distance_holder c R α hα hα1 hx hy
      calc
        ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖
            ≤ M * dist x y := hlinear
        _ ≤ M * (max 1 (2 * R) * dist x y ^ α) :=
          mul_le_mul_of_nonneg_left hgeometry hM
        _ = max 1 (2 * R) * M * dist x y ^ α := by ring

theorem within_jet_holder
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : Plane) (R : ℝ) (hR : 0 < R)
    (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Set Plane), S ⊆ closedBall c R →
        UniqueDiffOn ℝ S →
      ∀ (f : Plane → F), ContDiff ℝ 3 f →
      ∀ (M : ℝ), 0 ≤ M →
        (∀ x ∈ closedBall c R, ∀ n : ℕ, n ≤ 3 →
          ‖iteratedFDeriv ℝ n f x‖ ≤ M) →
        ∀ n : ℕ, n ≤ 2 →
          (∀ x ∈ S,
            ‖iteratedFDerivWithin ℝ n f S x‖ ≤ C * M) ∧
          (∀ x ∈ S, ∀ y ∈ S,
            ‖iteratedFDerivWithin ℝ n f S x -
                iteratedFDerivWithin ℝ n f S y‖ ≤
              C * M * dist x y ^ α) := by
  obtain ⟨C, hC, hambient⟩ :=
    ambient_jet_holder (F := F) c R hR α hα hα1
  refine ⟨C, hC, ?_⟩
  intro S hS hunique f hf M hM hbound n hn
  obtain ⟨hsup, hholder⟩ := hambient f hf M hM hbound n hn
  have heq :
      ∀ x ∈ S,
        iteratedFDerivWithin ℝ n f S x = iteratedFDeriv ℝ n f x := by
    intro x hx
    apply iteratedFDerivWithin_eq_iteratedFDeriv hunique
    · exact hf.contDiffAt.of_le
        (by exact_mod_cast (show n ≤ 3 by omega))
    · exact hx
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [heq x hx]
    exact hsup x (hS hx)
  · intro x hx y hy
    rw [heq x hx, heq y hy]
    exact hholder x (hS hx) y (hS hy)

end RadialPower.ProjectionWeak
