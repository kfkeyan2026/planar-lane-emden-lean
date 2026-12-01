import PaperGroundStatePowerVariation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateIndex

/-- The weighted stability inequality follows from an actual local
quotient minimum by differentiating the two power integrals. This lemma
does not assume a Hessian or a second-variation formula. -/
theorem multiplicative_weighted_stability
    {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
    {c k u w:X→ℝ} (hc:Integrable c μ)
    (hk:AEStronglyMeasurable k μ) (hu:AEStronglyMeasurable u μ)
    (hw:AEStronglyMeasurable w μ)
    {K M r s E S:ℝ} (hK:0≤K) (hr:1<r) (hs:2<s) (hE:0<E)
    (hkb:∀ᵐx∂μ,‖k x‖≤K) (hub:∀ᵐx∂μ,‖u x‖≤M ∧ ‖w x‖≤M)
    (hu0:∀ᵐx∂μ,0≤u x)
    (hmassc:(∫x,c x∂μ)=E) (hmassu:(∫x,(u x)^s∂μ)=E)
    (hscale:S*E^(r/s)=E)
    (hgap:∀ᶠt in 𝓝 (0:ℝ),
      S*(∫x,|u x+t*w x|^s∂μ)^(r/s)≤∫x,c x*(1+t*k x)^r∂μ)
    (horth:(∫x,(u x)^(s-1)*w x∂μ)=0) :
    (s-1)*(∫x,(u x)^(s-2)*w x^2∂μ)≤(r-1)*(∫x,c x*k x^2∂μ) := by
  obtain ⟨ha,hda⟩:=multiplicative_power_second_variation μ hc hk hK hkb r
  obtain ⟨hb,hdb⟩:=bounded_abs_power_second_variation μ hu hw hs hub
  have ha0:(∫x,c x*(1+(0:ℝ)*k x)^r∂μ)=E:=by
    simpa only[zero_mul,add_zero,Real.one_rpow,mul_one] using hmassc
  have hb0:(∫x,|u x+(0:ℝ)*w x|^s∂μ)=E:=by
    simp only[zero_mul,add_zero]
    calc
      (∫x,|u x|^s∂μ)=∫x,(u x)^s∂μ:=integral_congr_ae
        (hu0.mono fun x hx=>by dsimp only; rw[abs_of_nonneg hx])
      _=E:=hmassu
  have hdb0:(∫x,absPowerFirst s (u x+(0:ℝ)*w x)*w x∂μ)=0:=by
    simp only[zero_mul,add_zero]
    calc
      (∫x,absPowerFirst s (u x)*w x∂μ)=s*(∫x,(u x)^(s-1)*w x∂μ):=by
        rw[←integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hu0] with x hx
        rw[absPowerFirst_nonnegative (by linarith) hx]
        ring
      _=0:=by rw[horth,mul_zero]
  have hQ:(∫x,absPowerSecond s (u x)*w x^2∂μ)=
      s*(s-1)*(∫x,(u x)^(s-2)*w x^2∂μ):=by
    rw[←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hu0] with x hx
    rw[absPowerSecond_nonnegative hs hx]
    ring
  rw[hQ] at hdb
  have hineq:=quotient_gap_second_variation hE ha0 hb0 hscale hgap ha hb hda hdb hdb0
  have hs0:s≠0:=by linarith
  have hr0:0<r:=by linarith
  have heq:(r/s)*(s*(s-1)*(∫x,(u x)^(s-2)*w x^2∂μ))=
      r*((s-1)*(∫x,(u x)^(s-2)*w x^2∂μ)):=by field_simp
  rw[heq] at hineq
  have heq₂:r*(r-1)*(∫x,c x*k x^2∂μ)=r*((r-1)*(∫x,c x*k x^2∂μ)):=by ring
  rw[heq₂] at hineq
  exact (mul_le_mul_iff_right₀ hr0).mp hineq

end PlanarArxiv.GroundStateIndex
