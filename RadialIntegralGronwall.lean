import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

/-- Integral Gronwall with a variable continuous coefficient, proved by an
integrating factor. This is independent of any ODE conclusion. -/
theorem integral_gronwall {u k : ℝ → ℝ} {C R : ℝ} (hR : 0 ≤ R)
    (hu : ContinuousOn u (Icc 0 R)) (hk : ContinuousOn k (Icc 0 R))
    (hk0 : ∀ t ∈ Icc 0 R, 0 ≤ k t)
    (hineq : ∀ t ∈ Icc 0 R, u t ≤ C+∫ s in 0..t, k s*u s) :
    u R ≤ C*Real.exp (∫ s in 0..R, k s) := by
  let F : ℝ → ℝ := fun t => C+∫ s in 0..t, k s*u s
  let K : ℝ → ℝ := fun t => ∫ s in 0..t, k s
  have hku : ContinuousOn (fun t => k t*u t) (Icc 0 R) := hk.mul hu
  have hF : ContinuousOn F (Icc 0 R) := by
    apply continuousOn_const.add
    convert! intervalIntegral.continuousOn_primitive_interval
      (a := (0:ℝ)) (b := R) (μ := volume)
      (by simpa only [uIcc_of_le hR] using hku.integrableOn_Icc) using 1
    simp only [uIcc_of_le hR]
  have hK : ContinuousOn K (Icc 0 R) := by
    convert! intervalIntegral.continuousOn_primitive_interval
      (a := (0:ℝ)) (b := R) (μ := volume)
      (by simpa only [uIcc_of_le hR] using hk.integrableOn_Icc) using 1
    simp only [uIcc_of_le hR]
  have hFd (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt F (k t*u t) t := by
    have hi : IntervalIntegrable (fun s => k s*u s) volume 0 t :=
      (hku.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    exact (intervalIntegral.integral_hasDerivAt_right hi
      ⟨Icc 0 R,Icc_mem_nhds ht.1 ht.2,hku.aestronglyMeasurable measurableSet_Icc⟩
      (hku.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add C
  have hKd (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt K (k t) t := by
    have hi : IntervalIntegrable k volume 0 t :=
      (hk.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    exact intervalIntegral.integral_hasDerivAt_right hi
      ⟨Icc 0 R,Icc_mem_nhds ht.1 ht.2,hk.aestronglyMeasurable measurableSet_Icc⟩
      (hk.continuousAt (Icc_mem_nhds ht.1 ht.2))
  let H : ℝ → ℝ := fun t => F t*Real.exp (-K t)
  have hHd (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt H (k t*(u t-F t)*Real.exp (-K t)) t := by
    convert! (hFd t ht).mul ((hKd t ht).neg.exp) using 1
    simp only [Pi.neg_apply]
    ring
  have hHc : ContinuousOn H (Icc 0 R) := by
    exact hF.mul (Real.continuous_exp.comp_continuousOn hK.neg)
  have hanti : AntitoneOn H (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hHc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hHd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hHd t ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hk0 t ⟨ht.1.le,ht.2.le⟩)
          (sub_nonpos.mpr (hineq t ⟨ht.1.le,ht.2.le⟩))) (Real.exp_pos _).le
  have hbound := hanti ⟨le_rfl,hR⟩ ⟨hR,le_rfl⟩ hR
  have hbound' : F R*Real.exp (-K R) ≤ C := by
    simpa only [H,F,K,intervalIntegral.integral_same,add_zero,neg_zero,Real.exp_zero,mul_one] using hbound
  have hh := mul_le_mul_of_nonneg_right hbound' (Real.exp_pos (K R)).le
  have he : Real.exp (-K R)*Real.exp (K R)=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [mul_assoc,he,mul_one] at hh
  exact (hineq R ⟨hR,le_rfl⟩).trans hh

noncomputable def radialLogWeight (r : ℝ) := 1+Real.log (2+r)

lemma radialLogWeight_ge_one {r : ℝ} (hr : 0 ≤ r) : 1 ≤ radialLogWeight r := by
  have h := Real.log_nonneg (show (1:ℝ)≤2+r by linarith)
  dsimp [radialLogWeight]
  linarith

lemma radialLogWeight_pos {r : ℝ} (hr : 0 ≤ r) : 0 < radialLogWeight r :=
  lt_of_lt_of_le zero_lt_one (radialLogWeight_ge_one hr)

/-- The normalized Volterra kernel admits a majorant independent of its
outer radius. The t=0 value agrees with the removable continuous value. -/
lemma radial_log_kernel_bound {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 r) :
    0 ≤ t*Real.log (r/t) ∧
    t*Real.log (r/t)/radialLogWeight r ≤ t*(1+|Real.log t|) := by
  by_cases ht0 : t=0
  · simp [ht0]
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  constructor
  · exact mul_nonneg ht.1 (Real.log_nonneg ((one_le_div htp).mpr ht.2))
  · apply (div_le_iff₀ (radialLogWeight_pos hr.le)).mpr
    rw [Real.log_div hr.ne' htp.ne']
    have hlr := Real.log_le_log hr (show r ≤ 2+r by linarith)
    have hlt : -Real.log t ≤ |Real.log t| := neg_le_abs _
    have hL := radialLogWeight_ge_one hr.le
    have hb : Real.log r-Real.log t ≤ (1+|Real.log t|)*radialLogWeight r := by
      dsimp [radialLogWeight] at *
      nlinarith [abs_nonneg (Real.log t),mul_nonneg (abs_nonneg (Real.log t)) (show 0≤Real.log (2+r) by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb ht.1]

end PlanarRadial

#print axioms PlanarRadial.integral_gronwall
#print axioms PlanarRadial.radial_log_kernel_bound
