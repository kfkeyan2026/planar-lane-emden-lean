import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Metric

namespace RadialPower.SharpSchauder

theorem compact_cutoff_rescaled_C1_bound
    {eta : Complex → Real} (heta : ContDiff Real 1 eta)
    (hc : HasCompactSupport eta)
    {f : Real → Real} (hf : ContDiff Real 1 f) (hf0 : f 0 = 0) :
    ∃ C : Real, 0 < C ∧
      ∀ t : Real, 0 < t → t ≤ 1 →
        ContDiff Real 1 (fun z : Complex => eta z * f (t * z.re)) ∧
        HasCompactSupport (fun z : Complex => eta z * f (t * z.re)) ∧
        ∀ z : Complex,
          |eta z * f (t * z.re)| +
            ‖fderiv Real (fun w : Complex => eta w * f (t * w.re)) z‖ ≤ C * t := by
  have hetaD : Differentiable Real eta := heta.differentiable (by norm_num)
  have hfD : Differentiable Real f := hf.differentiable (by norm_num)
  obtain ⟨r, hr⟩ :=
    hc.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  let R : Real := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hzR : ∀ z ∈ tsupport eta, ‖z‖ ≤ R := by
    intro z hz
    exact (hr z hz).trans (le_max_left _ _)
  obtain ⟨a, ha⟩ :=
    hc.isCompact.exists_bound_of_continuousOn heta.continuous.continuousOn
  obtain ⟨d, hd⟩ :=
    hc.isCompact.exists_bound_of_continuousOn
      (heta.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨b, hb⟩ :=
    (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn
      (hf.continuous_fderiv (by norm_num)).continuousOn
  let A : Real := max a 1
  let D : Real := max d 1
  let B : Real := max b 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha' : ∀ z ∈ tsupport eta, |eta z| ≤ A := by
    intro z hz
    exact (show abs (eta z) ≤ a by
      simpa only [Real.norm_eq_abs] using ha z hz).trans (le_max_left _ _)
  have hd' : ∀ z ∈ tsupport eta, ‖fderiv Real eta z‖ ≤ D := by
    intro z hz
    exact (hd z hz).trans (le_max_left _ _)
  have hb' : ∀ x ∈ Icc (-R) R, ‖fderiv Real f x‖ ≤ B := by
    intro x hx
    exact (hb x hx).trans (le_max_left _ _)
  have hfbound : ∀ x ∈ Icc (-R) R, |f x| ≤ B * |x| := by
    intro x hx
    have hzero : (0 : Real) ∈ Icc (-R) R := by
      constructor <;> linarith
    have hmv : ‖f x - f 0‖ ≤ B * ‖x - 0‖ := by
      exact (convex_Icc (-R) R).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hfD y) hb' hzero hx
    simpa [hf0, Real.norm_eq_abs] using hmv
  refine ⟨A * B * R + B * R * D + A * B + 1, ?_, ?_⟩
  · positivity
  intro t ht ht1
  let L : Complex →L[Real] Real := t • Complex.reCLM
  have hL : ∀ z : Complex, L z = t * z.re := by
    intro z
    rfl
  have hLn : ‖L‖ ≤ t := by
    apply L.opNorm_le_bound ht.le
    intro z
    change ‖t * z.re‖ ≤ t * ‖z‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (le_of_lt ht)
  have hg : ContDiff Real 1 (fun z : Complex => f (t * z.re)) := by
    simpa only [Function.comp_def, hL] using hf.comp L.contDiff
  refine ⟨heta.mul hg, ?_, ?_⟩
  · change IsCompact (closure (Function.support (fun z : Complex => eta z * f (t * z.re))))
    apply hc.isCompact.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro z hz
    change eta z ≠ 0
    change eta z * f (t * z.re) ≠ 0 at hz
    intro he
    exact hz (by rw [he, zero_mul])
  intro z
  have hchain :
      HasFDerivAt (fun w : Complex => f (t * w.re))
        ((fderiv Real f (t * z.re)).comp L) z := by
    simpa only [Function.comp_def, hL] using
      (hfD (L z)).hasFDerivAt.comp z L.hasFDerivAt
  have hprod :
      HasFDerivAt (fun w : Complex => eta w * f (t * w.re))
        (eta z • ((fderiv Real f (t * z.re)).comp L) +
          f (t * z.re) • fderiv Real eta z) z := by
    simpa only [Pi.mul_def] using (hetaD z).hasFDerivAt.mul hchain
  by_cases hz : z ∈ tsupport eta
  · have hxabs : |t * z.re| ≤ t * R := by
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm z).trans (hzR z hz)) (le_of_lt ht)
    have htr : t * R ≤ R := by nlinarith
    have hx : t * z.re ∈ Icc (-R) R := by
      have hh := hxabs.trans htr
      exact abs_le.mp hh
    have hfv : |f (t * z.re)| ≤ B * t * R := by
      have hh := (hfbound (t * z.re) hx).trans
        (mul_le_mul_of_nonneg_left hxabs (le_of_lt hB))
      nlinarith
    have hcomp :
        ‖(fderiv Real f (t * z.re)).comp L‖ ≤ B * t := by
      exact ContinuousLinearMap.opNorm_comp_le _ _ |>.trans
        (mul_le_mul (hb' _ hx) hLn (norm_nonneg _) (le_of_lt hB))
    have hder :
        ‖fderiv Real (fun w : Complex => eta w * f (t * w.re)) z‖ ≤
          A * (B * t) + (B * t * R) * D := by
      rw [hprod.fderiv]
      calc
        _ ≤ ‖eta z • ((fderiv Real f (t * z.re)).comp L)‖ +
            ‖f (t * z.re) • fderiv Real eta z‖ := norm_add_le _ _
        _ = |eta z| * ‖(fderiv Real f (t * z.re)).comp L‖ +
            |f (t * z.re)| * ‖fderiv Real eta z‖ := by
              simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ A * (B * t) + (B * t * R) * D := by
          exact add_le_add
            (mul_le_mul (ha' z hz) hcomp (norm_nonneg _) (le_of_lt hA))
            (mul_le_mul hfv (hd' z hz) (norm_nonneg _) (by positivity))
    have hval : |eta z * f (t * z.re)| ≤ A * (B * t * R) := by
      rw [abs_mul]
      exact mul_le_mul (ha' z hz) hfv (abs_nonneg _) (le_of_lt hA)
    nlinarith
  · have he : eta z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hde : fderiv Real eta z = 0 := fderiv_of_notMem_tsupport Real hz
    rw [hprod.fderiv, he, hde]
    simp only [zero_mul, abs_zero, zero_smul, smul_zero, add_zero, norm_zero]
    positivity

end RadialPower.SharpSchauder
