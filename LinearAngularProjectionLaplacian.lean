import LinearPolarLaplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Actual spatial C2 derivatives and a genuine angular eigenfunction imply
this exact weighted radial Laplacian identity. -/
theorem actual_radial_projection_laplacian {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (w : C(AddCircle (1:ℝ),ℝ)) {lam : ℝ}
    (hw : ContDiff ℝ 2 (fun t : ℝ => w (t:AddCircle (1:ℝ))))
    (hw0 : w ((1:ℝ):AddCircle (1:ℝ)) = w ((0:ℝ):AddCircle (1:ℝ)))
    (hw1 : deriv (fun t : ℝ => w (t:AddCircle (1:ℝ))) 1 =
      deriv (fun t : ℝ => w (t:AddCircle (1:ℝ))) 0)
    (hwe : ∀ t : ℝ, deriv (deriv (fun s : ℝ => w (s:AddCircle (1:ℝ)))) t =
      -((2*Real.pi)^2*lam)*w (t:AddCircle (1:ℝ))) (r : ℝ) :
    let A := rayAngularAverage AddCircle.haarAddCircle f (fourier (T:=1) 1) w
    r^2*deriv (deriv A) r+r*deriv A r-lam*A r =
      r^2*rayAngularAverage AddCircle.haarAddCircle (Laplacian.laplacian f) (fourier (T:=1) 1) w r := by
  dsimp only
  let A := rayAngularAverage AddCircle.haarAddCircle f (fourier (T:=1) 1) w
  let e := unitAngularCurve
  let W := fun t : ℝ => w (t:AddCircle (1:ℝ))
  let T := fun t : ℝ => f (r • e t)
  let R := fun t : ℝ => fderiv ℝ (fderiv ℝ f) (r • e t) (e t) (e t)*W t
  let D := fun t : ℝ => fderiv ℝ f (r • e t) (e t)*W t
  let L := fun t : ℝ => Laplacian.laplacian f (r • e t)*W t
  have ht := actual_polar_trace_periodic hf r
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hddf : Continuous (fderiv ℝ (fderiv ℝ f)) := hdf.continuous_fderiv (by norm_num)
  have he : Continuous e := unitAngularCurve_C2.continuous
  have hcW : Continuous W := hw.continuous
  have hR : IntervalIntegrable R volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [R]
    fun_prop
  have hD : IntervalIntegrable D volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [D]
    fun_prop
  have hddT : Continuous (deriv (deriv T)) := by
    have ht1 : ContDiff ℝ 1 (deriv T) := (ht.1.of_le (by norm_num) : ContDiff ℝ (1+1) T).deriv'
    exact ((ht1.of_le (by norm_num) : ContDiff ℝ (0+1) (deriv T)).deriv').continuous
  have hT : IntervalIntegrable (fun t => deriv (deriv T) t*W t) volume 0 1 :=
    (hddT.mul hcW).intervalIntegrable 0 1
  have hp (t : ℝ) : (2*Real.pi)^2*r^2*L t =
      (2*Real.pi)^2*r^2*R t+(2*Real.pi)^2*r*D t+deriv (deriv T) t*W t := by
    have h := congrArg (fun a : ℝ => a*W t) (actual_polar_laplacian hf r t)
    dsimp only [L,R,D,T,e]
    nlinarith [h]
  have hint := intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=1) (fun t _ => hp t)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hR.const_mul _).add (hD.const_mul _)) hT,
    intervalIntegral.integral_add (hR.const_mul _) (hD.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hint
  have htint := periodic_eigenfunction_projection ht.1 hw ht.2.1 ht.2.2 hw0 hw1 hwe
  have hA := actual_radial_average_interval hf w r
  have hL : rayAngularAverage AddCircle.haarAddCircle (Laplacian.laplacian f) (fourier (T:=1) 1) w r =
      ∫ t in (0:ℝ)..1, L t := haar_one_eq_interval _
  change (∫ t in (0:ℝ)..1, deriv (deriv T) t*W t) =
    -((2*Real.pi)^2*lam)*(∫ t in (0:ℝ)..1, T t*W t) at htint
  have hAval : A r = (∫ t in (0:ℝ)..1, T t*W t) := hA.1
  have hRval : (∫ t in (0:ℝ)..1,R t) = deriv (deriv A) r := hA.2.2.symm
  have hDval : (∫ t in (0:ℝ)..1,D t) = deriv A r := hA.2.1.symm
  rw [htint,hRval,hDval,←hAval,←hL] at hint
  have homega : 0 < (2*Real.pi)^2 := sq_pos_of_pos (mul_pos (by norm_num) Real.pi_pos)
  apply (mul_left_cancel₀ homega.ne')
  nlinarith [hint]

end RadialPower.LinearInverse
