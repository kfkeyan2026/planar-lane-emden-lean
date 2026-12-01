import SharpOddDiskH2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter Metric
open scoped NNReal Topology ContDiff

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis SignedGreen

theorem oddDiskComplexPotential_odd {α : ℝ≥0} {S R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (f : FlatHolderData α S)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    oddDiskComplexPotential hα hα1 hR f (Complex.conjLIE z) =
      -oddDiskComplexPotential hα hα1 hR f z := by
  have hp := oddDiskDirichletPotential_spec hα hα1 hR f
  have ho := (disk_dirichlet_odd_of_complex_forcing hR
    (oddReflection_conj (fun z => f.1 z)) hp.2.1 hp.1.continuousOn).1
  have hx : planeComplex.symm z ∈ closedBall 0 R := by
    simpa only [mem_closedBall, dist_zero_right, planeComplex.symm.norm_map] using hz
  have he :
      planeAxisReflection (planeComplex.symm z) =
        planeComplex.symm (Complex.conjLIE z) := by
    apply planeComplex.injective
    simp only [planeComplex_planeAxisReflection, LinearIsometryEquiv.apply_symm_apply]
  simpa only [he, oddDiskComplexPotential, Function.comp_apply] using ho _ hx

theorem oddDiskComplexPotential_C2At_upper {α : ℝ≥0} {S R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (f : FlatHolderData α S)
    {z : ℂ} (hz : ‖z‖ < R) (hi : 0 < z.im) :
    ContDiffAt ℝ 2 (oddDiskComplexPotential hα hα1 hR f) z := by
  have hn : {w : ℂ | 0 ≤ w.im} ∈ 𝓝 z :=
    mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi)
      (fun w hw => (show 0 < w.im from hw).le)
  exact
    (oddDiskComplexPotential_C2 hα hα1 hR f
      (mem_ball_zero_iff.mpr hz) hi.le).contDiffAt hn

theorem oddDiskComplexPotential_C2At_lower {α : ℝ≥0} {S R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (f : FlatHolderData α S)
    {z : ℂ} (hz : ‖z‖ < R) (hi : z.im < 0) :
    ContDiffAt ℝ 2 (oddDiskComplexPotential hα hα1 hR f) z := by
  have hu := oddDiskComplexPotential_C2At_upper hα hα1 hR f
    (by simpa only [Complex.conjLIE.norm_map] using hz)
    (show 0 < (Complex.conjLIE z).im by simpa using hi)
  have hc := (hu.comp z Complex.conjLIE.toContinuousLinearEquiv.contDiff.contDiffAt).neg
  have he :
      (fun w => -oddDiskComplexPotential hα hα1 hR f (Complex.conjLIE w)) =ᶠ[𝓝 z]
        oddDiskComplexPotential hα hα1 hR f := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    rw [oddDiskComplexPotential_odd hα hα1 hR f w hw.le, neg_neg]
  exact hc.congr_of_eventuallyEq he.symm

private theorem complex_equiv_hessian (e : ℂ ≃L[ℝ] ℂ) (u : ℂ → ℝ)
    (x v w : ℂ) :
    iteratedFDeriv ℝ 2 (u ∘ e) x ![v, w] =
      iteratedFDeriv ℝ 2 u (e x) ![e v, e w] := by
  have h := e.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (mem_univ (e x)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  rw [h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem oddDisk_hessian_reflection {α : ℝ≥0} {S R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (f : FlatHolderData α S)
    {z : ℂ} (hz : ‖z‖ < R) (v w : ℂ) :
    iteratedFDeriv ℝ 2 (oddDiskComplexPotential hα hα1 hR f) (Complex.conjLIE z)
        ![Complex.conjLIE v, Complex.conjLIE w] =
      -iteratedFDeriv ℝ 2 (oddDiskComplexPotential hα hα1 hR f) z ![v, w] := by
  let u := oddDiskComplexPotential hα hα1 hR f
  have he : u ∘ Complex.conjLIE =ᶠ[𝓝 z] -u := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with x hx
    exact oddDiskComplexPotential_odd hα hα1 hR f x hx.le
  calc
    _ = iteratedFDeriv ℝ 2 (u ∘ Complex.conjLIE.toContinuousLinearEquiv) z ![v, w] :=
      (complex_equiv_hessian Complex.conjLIE.toContinuousLinearEquiv u z v w).symm
    _ = _ := by
      change iteratedFDeriv ℝ 2 (u ∘ Complex.conjLIE) z ![v, w] = _
      rw [(he.iteratedFDeriv ℝ 2).self_of_nhds]
      simp only [iteratedFDeriv_neg_apply, neg_apply]
      rfl

theorem oddDisk_mixed_hessian_even {α : ℝ≥0} {S R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (f : FlatHolderData α S)
    {z : ℂ} (hz : ‖z‖ < R) :
    iteratedFDeriv ℝ 2 (oddDiskComplexPotential hα hα1 hR f) (Complex.conjLIE z)
        ![Complex.I, 1] =
      iteratedFDeriv ℝ 2 (oddDiskComplexPotential hα hα1 hR f) z ![Complex.I, 1] := by
  have h := oddDisk_hessian_reflection hα hα1 hR f hz Complex.I 1
  simpa only [Complex.conjLIE_apply, Complex.conj_I, map_one, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, neg_apply, neg_inj] using h

theorem oddDisk_normal_hessian_odd {α : ℝ≥0} {S R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (f : FlatHolderData α S)
    {z : ℂ} (hz : ‖z‖ < R) :
    iteratedFDeriv ℝ 2 (oddDiskComplexPotential hα hα1 hR f) (Complex.conjLIE z)
        ![Complex.I, Complex.I] =
      -iteratedFDeriv ℝ 2 (oddDiskComplexPotential hα hα1 hR f) z
        ![Complex.I, Complex.I] := by
  have h := oddDisk_hessian_reflection hα hα1 hR f hz Complex.I Complex.I
  simpa only [Complex.conjLIE_apply, Complex.conj_I, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, neg_neg, neg_apply] using h

end RadialPower.SharpSchauder
