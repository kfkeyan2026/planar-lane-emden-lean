import Mathlib
import PlanarPDE
import LinearLocalRescaling

set_option autoImplicit false
set_option maxHeartbeats 7000000

noncomputable section

namespace RadialPower.LocalDefects

open Set Metric
open scoped Topology

local notation "E" => EuclideanSpace Real (Fin 2)

theorem actual_local_normalized_system
    {D : PlanarPDE.Domain} {p q : Real}
    (s : PlanarPDE.Solution D p q) (hp : 0 < p) (hq : 0 < q)
    {ξ : E} {ρ δ A B : Real}
    (_hρ : 0 < ρ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hball : closedBall ξ ρ ⊆ D.region)
    (hbalU : δ ^ 2 * q * B ^ p / A = 1)
    (hbalV : δ ^ 2 * p * A ^ q / B = 1) :
    let T := fun y : E => ξ + δ • y
    let S := T ⁻¹' D.region
    let U := fun y : E => q * (s.u (T y) / A - 1)
    let V := fun y : E => p * (s.v (T y) / B - 1)
    IsOpen S ∧ closedBall (0 : E) (ρ / δ) ⊆ S ∧
      ContDiffOn Real 2 U S ∧ ContDiffOn Real 2 V S ∧
      ∀ y ∈ S, 0 < 1 + U y / q ∧ 0 < 1 + V y / p ∧
        -Laplacian.laplacian U y = (1 + V y / p) ^ p ∧
        -Laplacian.laplacian V y = (1 + U y / q) ^ q := by
  let T : E → E := fun y => ξ + δ • y
  let S : Set E := T ⁻¹' D.region
  let U : E → Real := fun y => q * (s.u (T y) / A - 1)
  let V : E → Real := fun y => p * (s.v (T y) / B - 1)
  change IsOpen S ∧ closedBall (0 : E) (ρ / δ) ⊆ S ∧
    ContDiffOn Real 2 U S ∧ ContDiffOn Real 2 V S ∧
    ∀ y ∈ S, 0 < 1 + U y / q ∧ 0 < 1 + V y / p ∧
      -Laplacian.laplacian U y = (1 + V y / p) ^ p ∧
      -Laplacian.laplacian V y = (1 + U y / q) ^ q
  have hT : ContDiff Real 2 T := by
    dsimp [T]
    fun_prop
  have hS : IsOpen S := D.isOpen.preimage hT.continuous
  have hinc : closedBall (0 : E) (ρ / δ) ⊆ S := by
    intro y hy
    have hyNorm : ‖y‖ ≤ ρ / δ := by
      simpa only [mem_closedBall, dist_zero_right] using hy
    have hmul : δ * ‖y‖ ≤ ρ := by
      have := (le_div_iff₀ hδ).mp hyNorm
      nlinarith
    apply hball
    change dist (ξ + δ • y) ξ ≤ ρ
    simpa only [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hδ] using hmul
  have hu (y : E) (hy : y ∈ S) :
      ContDiffAt Real 2 (fun x : E => s.u (T x)) y :=
    (s.smooth_u (T y) hy).comp y hT.contDiffAt
  have hv (y : E) (hy : y ∈ S) :
      ContDiffAt Real 2 (fun x : E => s.v (T x)) y :=
    (s.smooth_v (T y) hy).comp y hT.contDiffAt
  have hU (y : E) (hy : y ∈ S) : ContDiffAt Real 2 U y := by
    have h := hu y hy
    dsimp [U]
    fun_prop
  have hV (y : E) (hy : y ∈ S) : ContDiffAt Real 2 V y := by
    have h := hv y hy
    dsimp [V]
    fun_prop
  have hUid :
      U = (q / A) • (fun y : E => s.u (T y)) - (fun _ : E => q) := by
    funext y
    simp only [U, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hVid :
      V = (p / B) • (fun y : E => s.v (T y)) - (fun _ : E => p) := by
    funext y
    simp only [V, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hBp : 0 < B ^ p := Real.rpow_pos_of_pos hB p
  have hAq : 0 < A ^ q := Real.rpow_pos_of_pos hA q
  have hcU : (q / A) * δ ^ 2 = 1 / B ^ p := by
    have hb : δ ^ 2 * q * B ^ p = A :=
      (div_eq_one_iff_eq hA.ne').mp hbalU
    field_simp [hA.ne', hBp.ne']
    nlinarith [hb]
  have hcV : (p / B) * δ ^ 2 = 1 / A ^ q := by
    have hb : δ ^ 2 * p * A ^ q = B :=
      (div_eq_one_iff_eq hB.ne').mp hbalV
    field_simp [hB.ne', hAq.ne']
    nlinarith [hb]
  refine ⟨hS, hinc, ?_, ?_, ?_⟩
  · intro y hy
    exact (hU y hy).contDiffWithinAt
  · intro y hy
    exact (hV y hy).contDiffWithinAt
  · intro y hy
    have hnormU : 1 + U y / q = s.u (T y) / A := by
      dsimp [U]
      field_simp [hq.ne']
      ring
    have hnormV : 1 + V y / p = s.v (T y) / B := by
      dsimp [V]
      field_simp [hp.ne']
      ring
    have hlU :
        Laplacian.laplacian U y =
          (q / A) * (δ ^ 2 * Laplacian.laplacian s.u (T y)) := by
      have hs :
          ContDiffAt Real 2 ((q / A) • (fun x : E => s.u (T x))) y :=
        (hu y hy).const_smul (q / A)
      rw [hUid, hs.laplacian_sub
        (contDiffAt_const : ContDiffAt Real 2 (fun _ : E => q) y)]
      rw [InnerProductSpace.laplacian_smul (q / A) (hu y hy)]
      simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero,
        smul_eq_mul]
      rw [RadialPower.ProjectedLinear.laplacian_translate_rescale
        s.u ξ hδ.ne' y]
    have hlV :
        Laplacian.laplacian V y =
          (p / B) * (δ ^ 2 * Laplacian.laplacian s.v (T y)) := by
      have hs :
          ContDiffAt Real 2 ((p / B) • (fun x : E => s.v (T x))) y :=
        (hv y hy).const_smul (p / B)
      rw [hVid, hs.laplacian_sub
        (contDiffAt_const : ContDiffAt Real 2 (fun _ : E => p) y)]
      rw [InnerProductSpace.laplacian_smul (p / B) (hv y hy)]
      simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero,
        smul_eq_mul]
      rw [RadialPower.ProjectedLinear.laplacian_translate_rescale
        s.v ξ hδ.ne' y]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnormU]
      exact div_pos (s.positive_u (T y) hy) hA
    · rw [hnormV]
      exact div_pos (s.positive_v (T y) hy) hB
    · rw [hlU, hnormV,
        Real.div_rpow (s.positive_v (T y) hy).le hB.le]
      calc
        -((q / A) * (δ ^ 2 * Laplacian.laplacian s.u (T y))) =
            ((q / A) * δ ^ 2) * (-Laplacian.laplacian s.u (T y)) := by
              ring
        _ = (1 / B ^ p) * (s.v (T y)) ^ p := by
          rw [hcU, s.equation_u (T y) hy]
        _ = (s.v (T y)) ^ p / B ^ p := by ring
    · rw [hlV, hnormU,
        Real.div_rpow (s.positive_u (T y) hy).le hA.le]
      calc
        -((p / B) * (δ ^ 2 * Laplacian.laplacian s.v (T y))) =
            ((p / B) * δ ^ 2) * (-Laplacian.laplacian s.v (T y)) := by
              ring
        _ = (1 / A ^ q) * (s.u (T y)) ^ q := by
          rw [hcV, s.equation_v (T y) hy]
        _ = (s.u (T y)) ^ q / A ^ q := by ring

end RadialPower.LocalDefects
