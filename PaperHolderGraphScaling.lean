import PaperC2SmallSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace PlanarArxiv.BoundaryGeometry

def scaledHolderGraph (chi : ℝ → ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  chi (r * x) / r

theorem contDiff_scaledHolderGraph {chi : ℝ → ℝ}
    (hchi : ContDiff ℝ 2 chi) (r : ℝ) :
    ContDiff ℝ 2 (scaledHolderGraph chi r) := by
  have hlin : ContDiff ℝ 2 (fun x : ℝ => r * x) :=
    contDiff_const.mul contDiff_id
  change ContDiff ℝ 2 (fun x => chi (r*x) / r)
  exact (hchi.comp hlin).div_const r

private theorem holderGraph_contDiff_deriv {chi : ℝ → ℝ}
    (hchi : ContDiff ℝ 2 chi) : ContDiff ℝ 1 (deriv chi) := by
  exact hchi.deriv'

theorem deriv_scaledHolderGraph {chi : ℝ → ℝ} {r : ℝ}
    (hchi : ContDiff ℝ 2 chi) (hr : 0 < r) (x : ℝ) :
    deriv (scaledHolderGraph chi r) x = deriv chi (r * x) := by
  have hlin : HasDerivAt (fun z : ℝ => r * z) r x := by
    simpa using (hasDerivAt_id x).const_mul r
  have houter : HasDerivAt chi (deriv chi (r * x)) (r * x) :=
    ((hchi.differentiable (by norm_num)) (r * x)).hasDerivAt
  have hcomp :
      HasDerivAt (scaledHolderGraph chi r) (deriv chi (r * x) * r / r) x := by
    change HasDerivAt (fun z => chi (r*z)/r) _ x
    exact (houter.comp x hlin).div_const r
  simpa [hr.ne'] using hcomp.deriv

theorem deriv_deriv_scaledHolderGraph {chi : ℝ → ℝ} {r : ℝ}
    (hchi : ContDiff ℝ 2 chi) (hr : 0 < r) (x : ℝ) :
    deriv (deriv (scaledHolderGraph chi r)) x =
      r * deriv (deriv chi) (r * x) := by
  have hfun : deriv (scaledHolderGraph chi r) = fun z => deriv chi (r * z) :=
    funext (deriv_scaledHolderGraph hchi hr)
  have hlin : HasDerivAt (fun z : ℝ => r * z) r x := by
    simpa using (hasDerivAt_id x).const_mul r
  have houter :
      HasDerivAt (deriv chi) (deriv (deriv chi) (r * x)) (r * x) :=
    (((holderGraph_contDiff_deriv hchi).differentiable (by norm_num))
      (r * x)).hasDerivAt
  rw [hfun]
  simpa only [Function.comp_def, mul_comm] using (houter.comp x hlin).deriv

private theorem holderGraph_deriv_lipschitz {chi : ℝ → ℝ} {A M : ℝ}
    (hchi : ContDiff ℝ 2 chi)
    (hM : ∀ s : ℝ, |s| ≤ A → |deriv (deriv chi) s| ≤ M)
    {s t : ℝ} (hs : |s| ≤ A) (ht : |t| ≤ A) :
    |deriv chi s - deriv chi t| ≤ M * |s - t| := by
  have hdiff : Differentiable ℝ (deriv chi) :=
    (holderGraph_contDiff_deriv hchi).differentiable (by norm_num)
  have ordered (a b : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ A) (hab : a < b) :
      |deriv chi b - deriv chi a| ≤ M * |b - a| := by
    obtain ⟨c, hc, hsec⟩ :=
      exists_deriv_eq_slope (deriv chi) hab hdiff.continuous.continuousOn
        hdiff.differentiableOn
    have hcA : |c| ≤ A :=
      abs_le.mpr
        ⟨(abs_le.mp ha).1.trans hc.1.le, hc.2.le.trans (abs_le.mp hb).2⟩
    have heq : deriv chi b - deriv chi a = deriv (deriv chi) c * (b - a) :=
      ((eq_div_iff (sub_ne_zero.mpr hab.ne.symm)).mp hsec).symm
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM c hcA) (abs_nonneg _)
  rcases lt_trichotomy s t with hst | hst | hts
  · rw [abs_sub_comm (deriv chi s) (deriv chi t), abs_sub_comm s t]
    exact ordered s t hs ht hst
  · subst t
    simp
  · exact ordered t s ht hs hts

private theorem holderGraph_rpow_downgrade {d D a b : ℝ}
    (hd : 0 ≤ d) (hdD : d ≤ D) (hb : 0 < b) (hba : b ≤ a) :
    d ^ a ≤ D ^ (a - b) * d ^ b := by
  rcases hd.eq_or_lt with hzero | hpos
  · subst d
    rw [Real.zero_rpow (hb.trans_le hba).ne', Real.zero_rpow hb.ne', mul_zero]
  · have hexp : a - b + b = a := by ring
    calc
      d ^ a = d ^ (a - b) * d ^ b := by
        rw [← Real.rpow_add hpos, hexp]
      _ ≤ D ^ (a - b) * d ^ b :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hd hdD (sub_nonneg.mpr hba))
          (Real.rpow_nonneg hd _)

theorem scaledHolderGraph_bounds {chi : ℝ → ℝ} {r R alpha beta M H : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hbeta : 0 < beta) (hba : beta ≤ alpha) (ha1 : alpha ≤ 1)
    (hchi : ContDiff ℝ 2 chi) (hzero : deriv chi 0 = 0)
    (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hsecond : ∀ s : ℝ, |s| ≤ r * R → |deriv (deriv chi) s| ≤ M)
    (hholder : ∀ s t : ℝ, |s| ≤ r * R → |t| ≤ r * R →
      |deriv (deriv chi) s - deriv (deriv chi) t| ≤ H * |s - t| ^ alpha)
    {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |deriv (scaledHolderGraph chi r) x| ≤ r * M * R ∧
    |deriv (deriv (scaledHolderGraph chi r)) x| ≤ r * M ∧
    |deriv (scaledHolderGraph chi r) x - deriv (scaledHolderGraph chi r) y| ≤
      r * M * (2 * R) ^ (1 - beta) * |x - y| ^ beta ∧
    |deriv (deriv (scaledHolderGraph chi r)) x -
        deriv (deriv (scaledHolderGraph chi r)) y| ≤
      r ^ (1 + alpha) * H * (2 * R) ^ (alpha - beta) * |x - y| ^ beta := by
  have hscale (z : ℝ) (hz : |z| ≤ R) : |r * z| ≤ r * R := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hz hr.le
  have hdist : |x - y| ≤ 2 * R := by
    have htriangle : |x - y| ≤ |x| + |y| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y
    calc
      |x - y| ≤ |x| + |y| := htriangle
      _ ≤ R + R := add_le_add hx hy
      _ = 2 * R := by ring
  have hscaleDist : |r * x - r * y| = r * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos hr]
  have hfirst := holderGraph_deriv_lipschitz hchi hsecond (hscale x hx)
    (show |(0 : ℝ)| ≤ r * R by simpa using mul_nonneg hr.le hR.le)
  rw [hzero, sub_zero, sub_zero] at hfirst
  have hfirstDiff :=
    holderGraph_deriv_lipschitz hchi hsecond (hscale x hx) (hscale y hy)
  have hdownOne : |x - y| ≤ (2 * R) ^ (1 - beta) * |x - y| ^ beta := by
    simpa only [Real.rpow_one] using
      holderGraph_rpow_downgrade (abs_nonneg (x - y)) hdist hbeta (hba.trans ha1)
  have hdownAlpha :=
    holderGraph_rpow_downgrade (abs_nonneg (x - y)) hdist hbeta hba
  have hrpow : r * r ^ alpha = r ^ (1 + alpha) := by
    rw [Real.rpow_add hr, Real.rpow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [deriv_scaledHolderGraph hchi hr]
    calc
      |deriv chi (r * x)| ≤ M * |r * x| := hfirst
      _ ≤ M * (r * R) := mul_le_mul_of_nonneg_left (hscale x hx) hM
      _ = r * M * R := by ring
  · rw [deriv_deriv_scaledHolderGraph hchi hr, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (hsecond _ (hscale x hx)) hr.le
  · rw [deriv_scaledHolderGraph hchi hr x, deriv_scaledHolderGraph hchi hr y]
    calc
      |deriv chi (r * x) - deriv chi (r * y)| ≤ M * |r * x - r * y| :=
        hfirstDiff
      _ = (r * M) * |x - y| := by rw [hscaleDist]; ring
      _ ≤ (r * M) * ((2 * R) ^ (1 - beta) * |x - y| ^ beta) :=
        mul_le_mul_of_nonneg_left hdownOne (mul_nonneg hr.le hM)
      _ = r * M * (2 * R) ^ (1 - beta) * |x - y| ^ beta := by ring
  · rw [deriv_deriv_scaledHolderGraph hchi hr x,
        deriv_deriv_scaledHolderGraph hchi hr y, ← mul_sub, abs_mul, abs_of_pos hr]
    calc
      r * |deriv (deriv chi) (r * x) - deriv (deriv chi) (r * y)| ≤
          r * (H * |r * x - r * y| ^ alpha) :=
        mul_le_mul_of_nonneg_left (hholder _ _ (hscale x hx) (hscale y hy)) hr.le
      _ = (r ^ (1 + alpha) * H) * |x - y| ^ alpha := by
        rw [hscaleDist, Real.mul_rpow hr.le (abs_nonneg _), ← hrpow]
        ring
      _ ≤ (r ^ (1 + alpha) * H) * ((2 * R) ^ (alpha - beta) * |x - y| ^ beta) :=
        mul_le_mul_of_nonneg_left hdownAlpha
          (mul_nonneg (Real.rpow_nonneg hr.le _) hH)
      _ = r ^ (1 + alpha) * H * (2 * R) ^ (alpha - beta) * |x - y| ^ beta := by
        ring

end PlanarArxiv.BoundaryGeometry
