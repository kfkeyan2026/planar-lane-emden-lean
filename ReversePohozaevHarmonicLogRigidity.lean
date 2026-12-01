import Mathlib.Analysis.Complex.Harmonic.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

namespace RadialPower.ReversePohozaev

open Complex Filter InnerProductSpace Metric Set
open scoped Topology

/-- Cauchy's first derivative estimate forces an entire function with
nonnegative sublinear power growth to be constant. -/
theorem entire_constant_of_sublinear_growth
    (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (M p : ℝ) (hM : 0 ≤ M) (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (hgrowth : ∀ z, ‖F z‖ ≤ M * (1 + ‖z‖) ^ p) :
    ∀ z w, F z = F w := by
  have hderiv : ∀ c, deriv F c = 0 := by
    intro c
    let D : ℝ := M * (2 : ℝ) ^ p
    have hlim :
        Tendsto (fun R : ℝ => D * R ^ (p - 1)) atTop (𝓝 0) := by
      have ht :
          Tendsto (fun R : ℝ => R ^ (p - 1)) atTop (𝓝 0) := by
        have he : -(1 - p) = p - 1 := by ring
        simpa only [he] using
          (tendsto_rpow_neg_atTop (sub_pos.mpr hp₁))
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := D)).mul ht
    have hbound :
        ∀ᶠ R : ℝ in atTop, ‖deriv F c‖ ≤ D * R ^ (p - 1) := by
      filter_upwards [eventually_ge_atTop (1 + ‖c‖)] with R hRlarge
      have hR : 0 < R := by
        have hc : 0 ≤ ‖c‖ := norm_nonneg c
        linarith
      have hsphere :
          ∀ z ∈ sphere c R, ‖F z‖ ≤ M * (2 * R) ^ p := by
        intro z hz
        have hdist : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
        have hnorm : ‖z‖ ≤ R + ‖c‖ := by
          calc
            ‖z‖ = ‖(z - c) + c‖ := by
              congr 1
              abel
            _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
            _ = R + ‖c‖ := by rw [hdist]
        have hbase : 1 + ‖z‖ ≤ 2 * R := by linarith
        exact (hgrowth z).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hbase hp₀) hM)
      calc
        ‖deriv F c‖ ≤ (M * (2 * R) ^ p) / R :=
          Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
            hR hF.diffContOnCl hsphere
        _ = D * R ^ (p - 1) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le,
            Real.rpow_sub hR p 1, Real.rpow_one]
          dsimp [D]
          ring
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim hbound)
  exact is_const_of_deriv_eq_zero hF hderiv

/-- A real harmonic function on the whole complex plane with a global
one-sided logarithmic upper bound is constant. -/
theorem harmonic_constant_of_logarithmic_upper_growth
    (h : ℂ → ℝ) (hh : HarmonicOnNhd h Set.univ)
    (A C : ℝ) (hA : 0 ≤ A)
    (hupper : ∀ z, h z ≤ C + A * Real.log (1 + ‖z‖)) :
    ∀ z w, h z = h w := by
  obtain ⟨H, hHanalytic, hHre⟩ :=
    hh.exists_analyticOnNhd_univ_re_eq
  have hH : Differentiable ℂ H :=
    fun z => (hHanalytic z (mem_univ z)).differentiableAt
  have hre : ∀ z, (H z).re = h z :=
    fun z => congrFun hHre z

  let k : ℝ := 2 * (A + 1)
  have hk : 0 < k := by
    dsimp [k]
    linarith
  let p : ℝ := A / k
  have hp₀ : 0 ≤ p := div_nonneg hA hk.le
  have hpHalf : p < (1 : ℝ) / 2 := by
    dsimp [p]
    apply (div_lt_iff₀ hk).mpr
    dsimp [k]
    linarith
  have hp₁ : p < 1 := by linarith

  let F : ℂ → ℂ := fun z => Complex.exp (H z / (k : ℂ))
  have hF : Differentiable ℂ F := by
    dsimp [F]
    exact Complex.differentiable_exp.comp (hH.div_const (k : ℂ))
  have hnorm : ∀ z, ‖F z‖ = Real.exp (h z / k) := by
    intro z
    dsimp [F]
    rw [Complex.norm_exp]
    congr 1
    simp [div_eq_mul_inv, Complex.mul_re, hre z]
    left
    field_simp

  have hgrowth :
      ∀ z, ‖F z‖ ≤ Real.exp (C / k) * (1 + ‖z‖) ^ p := by
    intro z
    have hbase : 0 < 1 + ‖z‖ := by positivity
    calc
      ‖F z‖ = Real.exp (h z / k) := hnorm z
      _ ≤ Real.exp ((C + A * Real.log (1 + ‖z‖)) / k) :=
        Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (hupper z) hk.le)
      _ = Real.exp (C / k) * (1 + ‖z‖) ^ p := by
        rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
        congr 1
        dsimp [p]
        ring

  have hconstant : ∀ z w, F z = F w :=
    entire_constant_of_sublinear_growth F hF
      (Real.exp (C / k)) p (Real.exp_pos _).le hp₀ hp₁ hgrowth
  intro z w
  have hexp : Real.exp (h z / k) = Real.exp (h w / k) := by
    simpa only [hnorm] using congrArg norm (hconstant z w)
  have hquot : h z / k = h w / k := Real.exp_injective hexp
  exact (div_left_inj' hk.ne').mp hquot

end RadialPower.ReversePohozaev
