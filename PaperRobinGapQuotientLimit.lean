import PaperMinimumEnergy
import PaperSourceCompactness

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology
namespace PlanarArxiv.RobinGap
open PlanarArxiv.Concentration

def quotientSlope (p q:ℝ):ℝ:=(p+q+2)/(p*q-1)

/-- The derivative of log(AB), combined with the harmonic exponent, has
this limit even when the exponent ratio does not converge. -/
theorem scaled_slope_tendsto {p q:ℕ→ℝ} (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop):
    Tendsto (fun n=>P (p n) (q n)*quotientSlope (p n) (q n)) atTop (𝓝 2):=by
  have hs:=(hp.atTop_add_atTop hq).const_div_atTop (2:ℝ)
  have hm:=(hp.atTop_mul_atTop₀ hq).const_div_atTop (1:ℝ)
  have H:=((tendsto_const_nhds (x:=(1:ℝ))).add hs).div ((tendsto_const_nhds (x:=(1:ℝ))).sub hm) (by norm_num)
  have H':=H.const_mul 2
  norm_num only [add_zero,sub_zero,div_one,mul_one] at H'
  apply H'.congr'
  filter_upwards [hp.eventually_gt_atTop 2,hq.eventually_gt_atTop 2] with n hn hn'
  have hprod:1<p n*q n:=by nlinarith
  have hsum:p n+q n≠0:=by linarith
  have hprod':p n*q n≠0:=by linarith
  change 2*((1+2/(p n+q n))/(1-1/(p n*q n)))=_
  unfold P quotientSlope
  field_simp

/-- Algebraic final step of Corollary 5.17. The energy ratio input is
the finite-exponent expansion at the same pair of exponents. -/
theorem sharp_gap_of_quotient {p q E M Δ:ℕ→ℝ} {k δ:ℝ}
    (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (hM:Tendsto (fun n=>P (p n) (q n)*M n) atTop (𝓝 atomMass))
    (hΔ:Tendsto Δ atTop (𝓝 δ))
    (herr:∃C:ℝ,0 ≤ C ∧ ∀ᶠn in atTop,
      |E n/M n-k-4*Real.pi*quotientSlope (p n) (q n)*Δ n| ≤ C/(p n)^2):
    Tendsto (fun n=>(P (p n) (q n))^2*(E n-k*M n)) atTop (𝓝 (64*Real.pi^2*Real.exp 1*δ)):=by
  obtain ⟨C,hC,hbound⟩:=herr
  let H n:=P (p n) (q n)
  let d n:=E n/M n-k-4*Real.pi*quotientSlope (p n) (q n)*Δ n
  have hcorr:Tendsto (fun n=>H n*d n) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun n=>norm_nonneg _)) _ (hp.const_div_atTop (2*C))
    filter_upwards [hbound,hp.eventually_gt_atTop 0,hq.eventually_gt_atTop 0] with n hn h₁ h₂
    have hP:0<H n:=by dsimp [H,P];positivity
    have hmax:H n ≤ 2*p n:=(harmonic_le_twice_minimum h₁ h₂).trans (by gcongr;exact min_le_left _ _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hP]
    calc
      _ ≤ (2*p n)*(C/(p n)^2):=mul_le_mul hmax hn (abs_nonneg _) (by positivity)
      _ = _:=by field_simp
  have hmain:=((scaled_slope_tendsto hp hq).const_mul (4*Real.pi)).mul hΔ
  have total:=hM.mul (hmain.add hcorr)
  have heq:atomMass*(4*Real.pi*2*δ+0)=64*Real.pi^2*Real.exp 1*δ:=by unfold atomMass;ring
  rw [heq] at total
  apply total.congr'
  filter_upwards [hM.eventually (lt_mem_nhds atomMass_pos)] with n hpos
  have hn:M n≠0:=by intro h;change 0<P (p n) (q n)*M n at hpos;rw [h,mul_zero] at hpos;exact hpos.false
  change (H n*M n)*(4*Real.pi*(H n*quotientSlope (p n) (q n))*Δ n+H n*d n)=(H n)^2*(E n-k*M n)
  dsimp [d]
  field_simp;ring

end PlanarArxiv.RobinGap
