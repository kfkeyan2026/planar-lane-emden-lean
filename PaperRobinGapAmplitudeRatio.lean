import PaperRobinGapQuotientLimit
import ProjectionAmplitudes

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology BigOperators
namespace PlanarArxiv.RobinGap
open Concentration RadialPower.ProjectionCell

def cellAmplitudeProduct (p q L:ℝ):ℝ:=amplitudeU p q L*amplitudeV p q L

theorem cellAmplitudeProduct_ratio (p q L G:ℝ):
    cellAmplitudeProduct p q L/cellAmplitudeProduct p q G=
      Real.exp (2*quotientSlope p q*(L-G)):=by
  unfold cellAmplitudeProduct amplitudeU amplitudeV quotientSlope
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_sub]
  congr 1
  ring

theorem scaled_exp_increment {H x:ℕ→ℝ} {s:ℝ}
    (hx:Tendsto x atTop (𝓝 0)) (hs:Tendsto (fun n=>H n*x n) atTop (𝓝 s)):
    Tendsto (fun n=>H n*(Real.exp (x n)-1)) atTop (𝓝 s):=by
  have herr:Tendsto (fun n=>H n*(Real.exp (x n)-1-x n)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _
      (show Tendsto (fun n=>|H n*x n| * |x n|) atTop (𝓝 0) by
        simpa only [abs_zero,mul_zero] using hs.abs.mul hx.abs)
    filter_upwards [hx.abs.eventually (gt_mem_nhds (show |(0:ℝ)|<1 by norm_num))] with n hn
    rw [Real.norm_eq_abs,abs_mul,abs_mul,mul_assoc,←pow_two,sq_abs]
    exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hn.le) (abs_nonneg _)
  have total:=hs.add herr
  simp only [add_zero] at total
  exact total.congr' (Eventually.of_forall fun _=>by dsimp only;ring)

theorem matched_amplitude_ratio_limit {p q L G:ℕ→ℝ} {Δ:ℝ}
    (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (hL:Tendsto (fun n=>L n-G n) atTop (𝓝 (2*Real.pi*Δ))):
    Tendsto (fun n=>P (p n) (q n)*(cellAmplitudeProduct (p n) (q n) (L n)/
      cellAmplitudeProduct (p n) (q n) (G n)-1)) atTop (𝓝 (8*Real.pi*Δ)):=by
  let H:=fun n=>P (p n) (q n)
  let x:=fun n=>2*quotientSlope (p n) (q n)*(L n-G n)
  have hxH:Tendsto (fun n=>H n*x n) atTop (𝓝 (8*Real.pi*Δ)):=by
    have hh:=((scaled_slope_tendsto hp hq).const_mul 2).mul hL
    convert! hh using 1
    · ext n;dsimp only [H,x];ring
    · congr 1;ring
  have hHt:Tendsto H atTop atTop:=PlanarPDE.EnergyBoundary.harmonic_parameter_tendsto hp hq
  have hx:Tendsto x atTop (𝓝 0):=by
    have hdiv:=hxH.mul (tendsto_inv_atTop_zero.comp hHt)
    simp only [mul_zero] at hdiv
    exact hdiv.congr' ((hHt.eventually_gt_atTop 0).mono (fun n hn=>by change H n*x n*(H n)⁻¹=x n;field_simp [hn.ne']))
  simpa only [cellAmplitudeProduct_ratio] using scaled_exp_increment hx hxH

end PlanarArxiv.RobinGap
