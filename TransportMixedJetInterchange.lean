import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.Transport

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem affine_jet
    {n : ℕ∞ω} (f : E → F) (hf : ContDiff ℝ n f)
    (c : E) (L : X →L[ℝ] E) (x : X)
    (j : ℕ) (hj : (j : ℕ∞ω) ≤ n) :
    iteratedFDeriv ℝ j (fun y => f (c + L y)) x =
      (iteratedFDeriv ℝ j f (c + L x)).compContinuousLinearMap
        (fun _ => L) := by
  have ht : ContDiff ℝ n (fun y : E => f (c + y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have h := L.iteratedFDeriv_comp_right ht x hj
  simpa only [Function.comp_def, iteratedFDeriv_comp_add_left] using h

private theorem affine_fderiv
    (f : E → F) (hf : Differentiable ℝ f)
    (c : E) (L : X →L[ℝ] E) (x v : X) :
    fderiv ℝ (fun y => f (c + L y)) x v =
      fderiv ℝ f (c + L x) (L v) := by
  have hL : HasFDerivAt (fun y => c + L y) L x :=
    L.hasFDerivAt.const_add c
  have h := ((hf (c + L x)).hasFDerivAt.comp x hL).fderiv
  exact congrArg (fun A : X →L[ℝ] F => A v) h

private theorem spatial_jet_eq
    {n : ℕ∞ω} (f : X × E → F) (hf : ContDiff ℝ n f)
    (a : X) (x : E) (j : ℕ) (hj : (j : ℕ∞ω) ≤ n) :
    iteratedFDeriv ℝ j (fun y => f (a, y)) x =
      (iteratedFDeriv ℝ j f (a, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ X E) := by
  simpa using
    affine_jet f hf (a, 0) (ContinuousLinearMap.inr ℝ X E) x j hj

private theorem parameter_fderiv_eq
    (f : X × E → F) (hf : Differentiable ℝ f)
    (a v : X) (x : E) :
    fderiv ℝ (fun b => f (b, x)) a v =
      fderiv ℝ f (a, x) (v, 0) := by
  simpa using
    affine_fderiv f hf (0, x) (ContinuousLinearMap.inl ℝ X E) a v

private theorem third_apply_right
    (f : E → F) (x u v w : E) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  rw [iteratedFDeriv_succ_apply_right]
  simp [iteratedFDeriv_two_apply, Fin.init, Fin.castSucc]

private theorem third_apply_left
    (f : E → F) (hf : ContDiff ℝ 3 f) (x u v w : E) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] =
      fderiv ℝ (fun y => iteratedFDeriv ℝ 2 f y ![v, w]) x u := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) x
  simpa using
    hd.iteratedFDeriv_succ_apply_left' (m := ![u, v, w])

private theorem third_swap_first
    (f : E → F) (hf : ContDiff ℝ 3 f) (x u v w : E) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] =
      iteratedFDeriv ℝ 3 f x ![v, u, w] := by
  have hd : ContDiff ℝ 2 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ (fderiv ℝ f) x :=
    (hd.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)
  rw [third_apply_right, third_apply_right]
  exact congrArg (fun A : E →L[ℝ] F => A w) (hs.eq u v)

private theorem third_swap_last
    (f : E → F) (hf : ContDiff ℝ 3 f) (x u v w : E) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] =
      iteratedFDeriv ℝ 3 f x ![u, w, v] := by
  have he :
      (fun y => iteratedFDeriv ℝ 2 f y ![v, w]) =
        (fun y => iteratedFDeriv ℝ 2 f y ![w, v]) := by
    funext y
    have hs : IsSymmSndFDerivAt ℝ f y :=
      (hf.contDiffAt (x := y)).isSymmSndFDerivAt (by norm_num)
    simpa [iteratedFDeriv_two_apply] using hs.eq v w
  rw [third_apply_left f hf, third_apply_left f hf, he]

private theorem jet_cycle
    (f : E → F) (hf : ContDiff ℝ 3 f)
    (x v : E) (j : ℕ) (hj : j ≤ 2) (m : Fin j → E) :
    iteratedFDeriv ℝ (j + 1) f x (Fin.cons v m) =
      iteratedFDeriv ℝ (j + 1) f x (Fin.snoc m v) := by
  interval_cases j
  · congr 1
    funext i
    fin_cases i
    simp [Fin.snoc_zero]
  · have hm : m = ![m 0] := by
      funext i
      fin_cases i
      rfl
    rw [hm]
    have hs : IsSymmSndFDerivAt ℝ f x :=
      (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)
    simpa [iteratedFDeriv_two_apply] using hs.eq v (m 0)
  · have hm : m = ![m 0, m 1] := by
      funext i
      fin_cases i <;> rfl
    have h :
        iteratedFDeriv ℝ 3 f x ![v, m 0, m 1] =
          iteratedFDeriv ℝ 3 f x ![m 0, m 1, v] :=
      (third_swap_first f hf x v (m 0) (m 1)).trans
        (third_swap_last f hf x (m 0) v (m 1))
    convert h using 2
    · rw [hm]
      funext i
      fin_cases i <;> simp
    · rw [hm]
      funext i
      fin_cases i <;> simp

private theorem directional_jet
    (f : E → F) (hf : ContDiff ℝ 3 f)
    (x v : E) (j : ℕ) (hj : j ≤ 2) :
    iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) x =
      fderiv ℝ (iteratedFDeriv ℝ j f) x v := by
  have hd : ContDiff ℝ 2 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num)
  have hj' : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast hj
  ext m
  calc
    iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) x m =
        iteratedFDeriv ℝ j (fderiv ℝ f) x m v :=
      iteratedFDeriv_clm_apply_const_apply hd hj'
    _ = iteratedFDeriv ℝ (j + 1) f x (Fin.snoc m v) := by
      simpa using
        (iteratedFDeriv_succ_apply_right
          (f := f) (x := x) (Fin.snoc m v)).symm
    _ = iteratedFDeriv ℝ (j + 1) f x (Fin.cons v m) :=
      (jet_cycle f hf x v j hj m).symm
    _ = fderiv ℝ (iteratedFDeriv ℝ j f) x v m := by
      simpa using
        (iteratedFDeriv_succ_apply_left
          (f := f) (x := x) (Fin.cons v m))

theorem mixed_spatial_jet_contDiff
    (f : X × E → F) (hf : ContDiff ℝ 3 f)
    (j : ℕ) (hj : j ≤ 2) :
    ContDiff ℝ 1
      (fun z : X × E =>
        iteratedFDeriv ℝ j (fun y => f (z.1, y)) z.2) := by
  have horder : (1 : ℕ∞ω) + j ≤ 3 := by
    exact_mod_cast (show 1 + j ≤ 3 by omega)
  have hj' : (j : ℕ∞ω) ≤ 3 := by
    exact_mod_cast (show j ≤ 3 by omega)
  let R : ((X × E) [×j]→L[ℝ] F) →L[ℝ] (E [×j]→L[ℝ] F) :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j => ContinuousLinearMap.inr ℝ X E)
  have h : ContDiff ℝ 1 (fun z : X × E => R (iteratedFDeriv ℝ j f z)) :=
    R.contDiff.comp (hf.iteratedFDeriv_right horder)
  have he :
      (fun z : X × E =>
        iteratedFDeriv ℝ j (fun y => f (z.1, y)) z.2) =
      (fun z : X × E => R (iteratedFDeriv ℝ j f z)) := by
    funext z
    exact spatial_jet_eq f hf z.1 z.2 j hj'
  rw [he]
  exact h

theorem mixed_parameter_spatial_jet
    (f : X × E → F) (hf : ContDiff ℝ 3 f)
    (a v : X) (x : E) (j : ℕ) (hj : j ≤ 2) :
    fderiv ℝ
        (fun b => iteratedFDeriv ℝ j (fun y => f (b, y)) x) a v =
      iteratedFDeriv ℝ j
        (fun y => fderiv ℝ (fun b => f (b, y)) a v) x := by
  have hj3 : (j : ℕ∞ω) ≤ 3 := by
    exact_mod_cast (show j ≤ 3 by omega)
  have hj2 : (j : ℕ∞ω) ≤ 2 := by
    exact_mod_cast hj
  have horder : (1 : ℕ∞ω) + j ≤ 3 := by
    exact_mod_cast (show 1 + j ≤ 3 by omega)
  have hJ : ContDiff ℝ 1 (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right horder
  have hP : ContDiff ℝ 1
      (fun b : X => iteratedFDeriv ℝ j (fun y => f (b, y)) x) :=
    (mixed_spatial_jet_contDiff f hf j hj).comp
      (contDiff_id.prodMk contDiff_const)
  have hDf : ContDiff ℝ 2 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num)
  let g : X × E → F := fun z => fderiv ℝ f z (v, 0)
  have hg : ContDiff ℝ 2 g :=
    hDf.clm_apply contDiff_const
  have hfg : Differentiable ℝ f :=
    hf.differentiable (by norm_num)
  have he :
      (fun y => fderiv ℝ (fun b => f (b, y)) a v) =
        (fun y => g (a, y)) := by
    funext y
    exact parameter_fderiv_eq f hfg a v y
  rw [he, spatial_jet_eq g hg a x j hj2]
  ext m
  let q : Fin j → X × E :=
    fun i => ContinuousLinearMap.inr ℝ X E (m i)
  let H : X × E → F :=
    fun z => iteratedFDeriv ℝ j f z q
  have hH : Differentiable ℝ H :=
    (hJ.differentiable (by norm_num)).continuousMultilinear_apply_const q
  have hscalar :
      (fun b : X => iteratedFDeriv ℝ j (fun y => f (b, y)) x m) =
        (fun b => H (b, x)) := by
    funext b
    rw [spatial_jet_eq f hf b x j hj3]
    rfl
  calc
    (fderiv ℝ
        (fun b => iteratedFDeriv ℝ j (fun y => f (b, y)) x) a v) m =
        fderiv ℝ
          (fun b => iteratedFDeriv ℝ j (fun y => f (b, y)) x m) a v :=
      (fderiv_continuousMultilinear_apply_const_apply
        ((hP.differentiable (by norm_num)) a) m v).symm
    _ = fderiv ℝ (fun b => H (b, x)) a v := by rw [hscalar]
    _ = fderiv ℝ H (a, x) (v, 0) :=
      parameter_fderiv_eq H hH a v x
    _ = (fderiv ℝ (iteratedFDeriv ℝ j f) (a, x) (v, 0)) q :=
      fderiv_continuousMultilinear_apply_const_apply
        ((hJ.differentiable (by norm_num)) (a, x)) q (v, 0)
    _ = iteratedFDeriv ℝ j g (a, x) q := by
      exact congrArg (fun A => A q)
        (directional_jet f hf (a, x) (v, 0) j hj).symm
    _ = ((iteratedFDeriv ℝ j g (a, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ X E)) m := rfl

end RadialPower.Transport
