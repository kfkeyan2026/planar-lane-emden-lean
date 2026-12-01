import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open InnerProductSpace

namespace RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem euler_derivative_contDiff {U : Plane → ℝ} (hU : ContDiff ℝ 3 U)
    (ξ : Plane) :
    ContDiff ℝ 2 (fun x => fderiv ℝ U x (x - ξ)) := by
  exact (hU.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiff_id.sub contDiff_const)

private theorem laplacian_add_at
    {f g : Plane → ℝ} {x : Plane}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian (fun y => f y + g y) x =
      Laplacian.laplacian f x + Laplacian.laplacian g x := by
  change Laplacian.laplacian (f + g) x = _
  exact hf.laplacian_add hg

private theorem laplacian_fin_sum_at
    {ι : Type*} (s : Finset ι) (f : ι → Plane → ℝ) (x : Plane)
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Laplacian.laplacian (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, Laplacian.laplacian (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      have hfi := hf i (Finset.mem_insert_self i s)
      have hfs : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hsum : ContDiffAt ℝ 2 (fun y => ∑ j ∈ s, f j y) x :=
        ContDiffAt.sum fun j hj => hfs j hj
      simp only [Finset.sum_insert hi]
      rw [laplacian_add_at hfi hsum, ih hfs]

theorem laplacian_euler_derivative {U : Plane → ℝ} (hU : ContDiff ℝ 3 U)
    (ξ x : Plane) :
    Laplacian.laplacian (fun y => fderiv ℝ U y (y - ξ)) x =
      fderiv ℝ (Laplacian.laplacian U) x (x - ξ) +
        2 * Laplacian.laplacian U x := by
  classical
  let b := stdOrthonormalBasis ℝ Plane
  let a : Fin (Module.finrank ℝ Plane) → Plane → ℝ :=
    fun i y => inner ℝ (b i) (y - ξ)
  let d : Fin (Module.finrank ℝ Plane) → Plane → ℝ :=
    fun i y => fderiv ℝ U y (b i)
  have hDU : ContDiff ℝ 2 (fderiv ℝ U) :=
    hU.fderiv_right (m := 2) (by norm_num)
  have ha (i : Fin (Module.finrank ℝ Plane)) : ContDiff ℝ 2 (a i) := by
    exact (contDiff_const : ContDiff ℝ 2 (fun _ : Plane => b i)).inner ℝ
      (contDiff_id.sub contDiff_const)
  have hd (i : Fin (Module.finrank ℝ Plane)) : ContDiff ℝ 2 (d i) :=
    hDU.clm_apply contDiff_const
  have hfa (i : Fin (Module.finrank ℝ Plane)) :
      fderiv ℝ (a i) = fun _ => innerSL ℝ (b i) := by
    funext y
    ext v
    dsimp [a]
    have hs :
        HasFDerivAt (fun z : Plane => z - ξ)
          (ContinuousLinearMap.id ℝ Plane - 0) y :=
      (hasFDerivAt_id y).sub (hasFDerivAt_const ξ y)
    rw [fderiv_inner_apply ℝ
      (f := fun _ : Plane => b i)
      (g := fun z : Plane => z - ξ)
      (differentiableAt_const (b i)) hs.differentiableAt v]
    rw [hs.fderiv]
    simp
  have hga (i : Fin (Module.finrank ℝ Plane)) :
      gradient (a i) x = b i := by
    apply (toDual ℝ Plane).injective
    ext v
    simp only [toDual_apply_apply, inner_gradient_left]
    rw [hfa]
    rfl
  have hla (i : Fin (Module.finrank ℝ Plane)) :
      Laplacian.laplacian (a i) x = 0 := by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_two_apply, hfa, fderiv_fun_const,
      Pi.zero_apply, _root_.zero_apply, Finset.sum_const_zero]
  have expansion (y : Plane) :
      ∑ i : Fin (Module.finrank ℝ Plane), a i y • b i = y - ξ := by
    simpa [a, real_inner_comm] using b.sum_repr' (y - ξ)
  have heuler :
      (fun y => fderiv ℝ U y (y - ξ)) =
        (fun y => ∑ i : Fin (Module.finrank ℝ Plane), a i y • d i y) := by
    funext y
    rw [← expansion y]
    simp [d]
  have hfixed (v : Plane) :
      fderiv ℝ (fun y => fderiv ℝ U y v) x v =
        fderiv ℝ (fderiv ℝ U) x v v := by
    rw [fderiv_clm_apply
      (hDU.differentiable (by norm_num) x)
      (differentiableAt_const v)]
    simp
  have htrace :
      ∑ i : Fin (Module.finrank ℝ Plane), fderiv ℝ (d i) x (b i) =
        Laplacian.laplacian U x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis U b]
    simp only [d, hfixed, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hterm (i : Fin (Module.finrank ℝ Plane)) :
      Laplacian.laplacian (fun y => a i y • d i y) x =
        a i x • fderiv ℝ (Laplacian.laplacian U) x (b i) +
          2 * fderiv ℝ (d i) x (b i) := by
    rw [(ha i).contDiffAt.laplacian_fun_smul (hd i).contDiffAt]
    rw [hga i, hla i]
    have H :
        Laplacian.laplacian (d i) x =
          fderiv ℝ (Laplacian.laplacian U) x (b i) :=
      hU.contDiffAt.laplacian_fderiv_apply (b i)
    rw [H]
    simp [smul_eq_mul]
  have hfirst :
      ∑ i : Fin (Module.finrank ℝ Plane),
          a i x • fderiv ℝ (Laplacian.laplacian U) x (b i) =
        fderiv ℝ (Laplacian.laplacian U) x (x - ξ) := by
    rw [← expansion x]
    simp
  rw [heuler]
  rw [laplacian_fin_sum_at Finset.univ
    (fun i y => a i y • d i y) x
    (fun i _ => ((ha i).smul (hd i)).contDiffAt)]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, hfirst, ← Finset.mul_sum, htrace]

end RadialPower.ProjectedLinear
