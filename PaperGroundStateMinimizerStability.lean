import PaperGroundStateWeightedVariation
import PaperGroundStateQuotient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open PlanarPDE.LeastEnergy PlanarPDE.GreenQuotient
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateIndex

/-- A minimizer of the complete signed Lp Green quotient is stable under
every bounded multiplicative source perturbation in the true tangent
hyperplane. No differentiability of an Lp norm is assumed. -/
theorem minimizer_multiplicative_stability
    {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
    {r s:ℝ} (hr:1<r) (hs:2<s)
    [Fact (1≤ENNReal.ofReal r)] [Fact (1≤ENNReal.ofReal s)]
    (T:Lp ℝ (ENNReal.ofReal r) μ→L[ℝ]Lp ℝ (ENNReal.ofReal s) μ)
    (hT:Function.Injective T) (f h:Lp ℝ (ENNReal.ofReal r) μ)
    (hfne:f≠0) (hmin:normQuotientInf T=‖f‖/‖T f‖)
    {f₀ k u w:X→ℝ}
    (hf:f=ᵐ[μ]f₀) (hh:h=ᵐ[μ]fun x=>f₀ x*k x)
    (hu:T f=ᵐ[μ]u) (hw:T h=ᵐ[μ]w)
    (hf0:∀ᵐx∂μ,0≤f₀ x) (hu0:∀ᵐx∂μ,0≤u x)
    (hk:AEStronglyMeasurable k μ)
    {K M E:ℝ} (hK:0≤K) (hE:0<E)
    (hkb:∀ᵐx∂μ,‖k x‖≤K) (hub:∀ᵐx∂μ,‖u x‖≤M ∧ ‖w x‖≤M)
    (hfn:‖f‖^r=E) (hun:‖T f‖^s=E)
    (horth:(∫x,(u x)^(s-1)*w x∂μ)=0) :
    (s-1)*(∫x,(u x)^(s-2)*w x^2∂μ)≤(r-1)*(∫x,(f₀ x)^r*k x^2∂μ) := by
  have hr0:0<r:=by linarith
  have hs0:0<s:=by linarith
  have hsn:s≠0:=hs0.ne'
  have hsr:s*(r/s)=r:=by field_simp
  have hfi:Integrable (fun x=>(f₀ x)^r) μ:=by
    have hhf:Integrable (fun x=>‖f x‖^r) μ:=by
      simpa only[ENNReal.toReal_ofReal hr0.le] using
        (Lp.memLp f).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
    apply hhf.congr
    filter_upwards [hf,hf0] with x hx hpos
    rw[hx,Real.norm_eq_abs,abs_of_nonneg hpos]
  have hmassf:(∫x,(f₀ x)^r∂μ)=E:=by
    rw[←hfn,←lp_integral_abs_rpow_eq_norm μ hr0]
    apply integral_congr_ae
    filter_upwards [hf,hf0] with x hx hpos
    rw[hx,abs_of_nonneg hpos]
  have hmassu:(∫x,(u x)^s∂μ)=E:=by
    rw[←hun,←lp_integral_abs_rpow_eq_norm μ hs0]
    apply integral_congr_ae
    filter_upwards [hu,hu0] with x hx hpos
    rw[hx,abs_of_nonneg hpos]
  have hum:AEStronglyMeasurable u μ:=(Lp.memLp (T f)).aestronglyMeasurable.congr hu
  have hwm:AEStronglyMeasurable w μ:=(Lp.memLp (T h)).aestronglyMeasurable.congr hw
  let S:ℝ:=(normQuotientInf T)^r
  have hTfn:‖T f‖≠0:=norm_ne_zero_iff.mpr
    (fun hz=>hfne (hT (hz.trans T.map_zero.symm)))
  have hscale:S*E^(r/s)=E:=by
    dsimp[S]
    rw[←hun,←Real.rpow_mul (norm_nonneg _),hsr,←Real.mul_rpow]
    · rw[hmin,div_mul_cancel₀ _ hTfn,hfn]
      exact hun.symm
    · rw[hmin]
      positivity
    · exact norm_nonneg _
  have hb (t:ℝ):(∫x,|u x+t*w x|^s∂μ)=‖T (f+t • h)‖^s:=by
    rw[←lp_integral_abs_rpow_eq_norm μ hs0]
    apply integral_congr_ae
    rw[map_add,map_smul]
    filter_upwards [Lp.coeFn_add (T f) (t • T h),Lp.coeFn_smul t (T h),hu,hw] with x ha hm he he'
    simp only[ha,Pi.add_apply,hm,Pi.smul_apply,smul_eq_mul,he,he']
  let R:ℝ:=(2*(K+1))⁻¹
  have hR:0<R:=by dsimp[R]; positivity
  have hgap:∀ᶠt in 𝓝 (0:ℝ),
      S*(∫x,|u x+t*w x|^s∂μ)^(r/s)≤∫x,(f₀ x)^r*(1+t*k x)^r∂μ:=by
    filter_upwards [ball_mem_nhds (0:ℝ) hR] with t ht
    have htp:∀ᵐx∂μ,0≤1+t*k x:=by
      filter_upwards [hkb] with x hx
      have htR:‖t‖≤R:=(by simpa only[mem_ball,dist_zero_right] using ht :‖t‖<R).le
      have htk:|t*k x|≤1/2:=by
        rw[abs_mul]
        calc
          |t| * |k x|≤R*K:=mul_le_mul htR hx (abs_nonneg _) hR.le
          _≤1/2:=by
            dsimp[R]
            rw[inv_mul_le_iff₀ (by positivity :0<2*(K+1))]
            linarith
      have htkl:-(1/2:ℝ)≤t*k x:=(abs_le.mp htk).1
      linarith
    have ha:(∫x,(f₀ x)^r*(1+t*k x)^r∂μ)=‖f+t • h‖^r:=by
      rw[←lp_integral_abs_rpow_eq_norm μ hr0]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f (t • h),Lp.coeFn_smul t h,hf,hh,hf0,htp] with x hax hsx hfx hhx hp hx
      simp only[hax,Pi.add_apply,hsx,Pi.smul_apply,smul_eq_mul,hfx,hhx]
      rw[show f₀ x+t*(f₀ x*k x)=f₀ x*(1+t*k x) by ring,
        abs_of_nonneg (mul_nonneg hp hx),Real.mul_rpow hp hx]
    rw[ha,hb,←Real.rpow_mul (norm_nonneg _),hsr]
    have hbasic:=normQuotientInf_mul_image_le T hT (f+t • h)
    have hS0:0≤normQuotientInf T:=by rw[hmin]; positivity
    have hp:=Real.rpow_le_rpow (mul_nonneg hS0 (norm_nonneg _)) hbasic hr0.le
    rwa[Real.mul_rpow hS0 (norm_nonneg _)] at hp
  exact multiplicative_weighted_stability μ hfi hk hum hwm hK hr hs hE hkb hub hu0
    hmassf hmassu hscale hgap horth

end PlanarArxiv.GroundStateIndex
