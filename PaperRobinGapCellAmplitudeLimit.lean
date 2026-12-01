import PaperIdentificationAmplitudeProduct
import PaperRobinGapAtomicTests

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Multicore
open RobinGap Concentration RadialPower RadialPower.ProjectionCell RadialPower.ReducedEquations RadialPower.Matching

theorem cell_product_limit_of_bounded_scale {k₀ k₁ t B:ℝ}
    {p q L:ℕ→ℝ} (hk₀:0<k₀) (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 t)) (ht:0<t)
    (hp:Tendsto p atTop atTop) (hp₀:∀n,0<p n) (hr:∀n,q n/p n∈Icc k₀ k₁) (hB:0≤B)
    (hb:∀ᶠn in atTop,|L n-p n*concentrationRate (q n/p n)|≤B):
    Tendsto (fun n=>cellAmplitudeProduct (p n) (q n) (L n)) atTop (𝓝 (Real.exp 1)):=by
  have hk:k₀≤k₁:=(hr 0).1.trans (hr 0).2
  obtain ⟨C,hC,hest⟩:=matched_product_log_correction hk₀ hk hB
  have hle:∀ᶠn in atTop,|cellAmplitudeProduct (p n) (q n) (L n)-
      Real.exp 1*(1-Real.log (p n)/(q n)-Real.log (p n)/p n)|≤C/p n:=by
    filter_upwards [hp.eventually hest,hb] with n h hn
    have h:=h _ (hr n) _ hn
    simpa only [div_mul_cancel₀ _ (hp₀ n).ne',add_sub_cancel] using h
  have hz:Tendsto (fun n=>C/p n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp hp).const_mul C
  have he:=squeeze_zero_norm' (f:=fun n=>cellAmplitudeProduct (p n) (q n) (L n)-Real.exp 1*(1-Real.log (p n)/(q n)-Real.log (p n)/p n)) hle hz
  have hx:Tendsto (fun n=>Real.log (p n)/p n) atTop (𝓝 0):=by
    have hh:Tendsto (fun x:ℝ=>Real.log x/x) atTop (𝓝 0):=by
      simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp hp
  have hy:Tendsto (fun n=>Real.log (p n)/q n) atTop (𝓝 0):=by
    have hh:=hx.div hκ ht.ne'
    simp only [zero_div] at hh
    apply hh.congr'
    filter_upwards with n
    change (Real.log (p n)/p n)/(q n/p n)=_
    field_simp [(hp₀ n).ne']
  have hbase:=(((tendsto_const_nhds (x:=(1:ℝ))).sub hy).sub hx).const_mul (Real.exp 1)
  simpa only [sub_zero,mul_one,zero_add,sub_add_cancel] using he.add hbase

end PlanarArxiv.Multicore