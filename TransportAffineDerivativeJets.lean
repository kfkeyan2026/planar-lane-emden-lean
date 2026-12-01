import ProjectionExteriorCutoffJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RadialPower.Transport

open ProjectionSpatial

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem norm_iteratedFDeriv_clm_apply_at_le
    {n : ℕ} {f : Plane → Plane →L[ℝ] ℝ}
    {g : Plane → Plane} {x : Plane}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y => f y (g y)) x‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨w, hw, hwo, hxw⟩ :=
    mem_nhds_iff.mp (inter_mem hu hv)
  have hb := norm_iteratedFDerivWithin_clm_apply
    (hfu.mono (fun y hy => (hw hy).1))
    (hgv.mono (fun y hy => (hw hy).2))
    hwo.uniqueDiffOn hxw (le_refl (n : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hwo hxw] using hb

private theorem translated_identity_jets_uniform (R : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ ξ x : Plane, ‖x - ξ‖ ≤ R →
        ∀ n : ℕ, n ≤ 2 →
          ‖iteratedFDeriv ℝ n (fun y : Plane => y - ξ) x‖ ≤ K := by
  let S : Set Plane := Metric.closedBall (0 : Plane) R
  have hS : IsCompact S := isCompact_closedBall (0 : Plane) R
  have hsmooth : ContDiff ℝ 2 (id : Plane → Plane) := contDiff_id
  have hb (j : Fin 3) :
      ∃ B : ℝ, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ (j : ℕ) (id : Plane → Plane) x‖ ≤ B := by
    apply hS.exists_bound_of_continuousOn
    intro x hx
    exact hsmooth.contDiffAt.continuousAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) |>.continuousWithinAt
  choose B hB using hb
  let K : ℝ := max 1 (∑ j : Fin 3, |B j|)
  refine ⟨K, le_max_left _ _, ?_⟩
  intro ξ x hxR n hn
  have hx : x - ξ ∈ S := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hxR
  let j : Fin 3 := ⟨n, by omega⟩
  have ht :
      iteratedFDeriv ℝ n (fun y : Plane => y - ξ) x =
        iteratedFDeriv ℝ n (id : Plane → Plane) (x - ξ) := by
    change iteratedFDeriv ℝ n
      (fun y : Plane => (id : Plane → Plane) (y - ξ)) x = _
    rw [iteratedFDeriv_comp_sub]
  rw [ht]
  calc
    ‖iteratedFDeriv ℝ n (id : Plane → Plane) (x - ξ)‖
        ≤ B j := hB j (x - ξ) hx
    _ ≤ |B j| := le_abs_self _
    _ ≤ ∑ i : Fin 3, |B i| :=
      Finset.single_le_sum
        (fun i _ => abs_nonneg (B i)) (Finset.mem_univ j)
    _ ≤ K := le_max_right _ _

private theorem constant_jet_norm_le (v x : Plane) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun _ : Plane => v) x‖ ≤ ‖v‖ := by
  cases n with
  | zero =>
      simp only [norm_iteratedFDeriv_zero]
      exact le_rfl
  | succ n =>
      rw [iteratedFDeriv_succ_const]
      simp

private theorem affine_jet_norm_le
    {R K : ℝ} (hK : 1 ≤ K)
    (hidentity :
      ∀ ξ x : Plane, ‖x - ξ‖ ≤ R →
        ∀ n : ℕ, n ≤ 2 →
          ‖iteratedFDeriv ℝ n (fun y : Plane => y - ξ) x‖ ≤ K)
    (ξ x v : Plane) (b : ℝ) (hxR : ‖x - ξ‖ ≤ R)
    (n : ℕ) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n
      (fun y : Plane => b • (y - ξ) - v) x‖ ≤
        K * (|b| + ‖v‖) := by
  have hp : ContDiffAt ℝ n (fun y : Plane => y - ξ) x :=
    contDiffAt_id.sub contDiffAt_const
  have heq :
      iteratedFDeriv ℝ n
        (fun y : Plane => b • (y - ξ) - v) x =
      iteratedFDeriv ℝ n
        (fun y : Plane => b • (y - ξ)) x -
      iteratedFDeriv ℝ n (fun _ : Plane => v) x :=
    iteratedFDeriv_sub_apply (hp.const_smul b) contDiffAt_const
  rw [heq, iteratedFDeriv_const_smul_apply' hp]
  calc
    ‖b • iteratedFDeriv ℝ n (fun y : Plane => y - ξ) x -
        iteratedFDeriv ℝ n (fun _ : Plane => v) x‖
        ≤ ‖b • iteratedFDeriv ℝ n (fun y : Plane => y - ξ) x‖ +
          ‖iteratedFDeriv ℝ n (fun _ : Plane => v) x‖ :=
      norm_sub_le _ _
    _ = |b| * ‖iteratedFDeriv ℝ n
          (fun y : Plane => y - ξ) x‖ +
          ‖iteratedFDeriv ℝ n (fun _ : Plane => v) x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |b| * K + ‖v‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (hidentity ξ x hxR n hn) (abs_nonneg b))
        (constant_jet_norm_le v x n)
    _ ≤ K * (|b| + ‖v‖) := by
      nlinarith [mul_nonneg (norm_nonneg v) (sub_nonneg.mpr hK)]

theorem affine_direction_two_jets (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Plane → ℝ) (ξ x v : Plane) (b A : ℝ),
        0 ≤ A →
        ‖x - ξ‖ ≤ R →
        ContDiffAt ℝ 3 f x →
        (∀ n : ℕ, n ≤ 3 →
          ‖iteratedFDeriv ℝ n f x‖ ≤ A) →
        ContDiffAt ℝ 2
          (fun y => fderiv ℝ f y (b • (y - ξ) - v)) x ∧
        ∀ n : ℕ, n ≤ 2 →
          ‖iteratedFDeriv ℝ n
            (fun y => fderiv ℝ f y (b • (y - ξ) - v)) x‖ ≤
              C * (|b| + ‖v‖) * A := by
  obtain ⟨K, hK, hidentity⟩ := translated_identity_jets_uniform R
  refine ⟨4 * K, by nlinarith, ?_⟩
  intro f ξ x v b A hA hxR hf hjets
  let g : Plane → Plane := fun y => b • (y - ξ) - v
  have hg : ContDiffAt ℝ 2 g x := by
    dsimp [g]
    exact ((contDiffAt_id.sub contDiffAt_const).const_smul b).sub
      contDiffAt_const
  have hdf : ContDiffAt ℝ 2 (fderiv ℝ f) x :=
    hf.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)
  refine ⟨hdf.clm_apply hg, ?_⟩
  intro n hn
  have hn' : (n : ℕ∞ω) ≤ 2 := by exact_mod_cast hn
  have hF (i : ℕ) (hi : i ≤ 2) :
      ‖iteratedFDeriv ℝ i (fderiv ℝ f) x‖ ≤ A := by
    rw [norm_iteratedFDeriv_fderiv]
    exact hjets (i + 1) (by omega)
  have hG (i : ℕ) (hi : i ≤ 2) :
      ‖iteratedFDeriv ℝ i g x‖ ≤ K * (|b| + ‖v‖) := by
    exact affine_jet_norm_le hK hidentity ξ x v b hxR i hi
  have hD : 0 ≤ K * (|b| + ‖v‖) :=
    mul_nonneg (by linarith) (add_nonneg (abs_nonneg b) (norm_nonneg v))
  have hchoose :
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) ≤ 4 := by
    interval_cases n <;> norm_num [Finset.sum_range_succ]
  calc
    ‖iteratedFDeriv ℝ n
        (fun y => fderiv ℝ f y (b • (y - ξ) - v)) x‖
        ≤ ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fderiv ℝ f) x‖ *
            ‖iteratedFDeriv ℝ (n - i) g x‖ :=
      norm_iteratedFDeriv_clm_apply_at_le
        (hdf.of_le hn') (hg.of_le hn')
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * A * (K * (|b| + ‖v‖)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ 2 := by
        have := Finset.mem_range.mp hi
        omega
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (hF i hi') (Nat.cast_nonneg _))
        (hG (n - i) (by omega))
        (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) *
          A * (K * (|b| + ‖v‖)) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ 4 * A * (K * (|b| + ‖v‖)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hchoose hA) hD
    _ = (4 * K) * (|b| + ‖v‖) * A := by ring

end RadialPower.Transport
