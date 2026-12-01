import PaperGroundStatePowerFactors
import PaperGroundStateWeightedDensity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
variable {X:Type*} [MeasurableSpace X] (μ:Measure X)

theorem L2_norm_sq_of_ae (f:Lp ℝ 2 μ) {g:X→ℝ} (he:f=ᵐ[μ]g):
    ‖f‖^2=∫x,(g x)^2∂μ:=by
  rw[←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only[hx,Real.inner_apply,pow_two]

theorem rootPower_multiplier_norm (p:ℝ) (hp:0≤p) {w:X→ℝ}
    (hw:∀ᵐx∂μ,0<w x) (hr:MemLp (fun x=>rootPower p (w x)) ∞ μ)
    (f:Lp ℝ 2 μ):
    ‖mulL2 μ (fun x=>rootPower p (w x)) hr f‖^2=
      p*(∫x,(w x)^(p-1)*(f x)^2∂μ):=by
  rw[L2_norm_sq_of_ae μ _ (mulL2_ae μ _ hr f),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw[mul_pow,rootPower_sq hp hx]
  ring

theorem statePower_direction_norm {p:ℝ} {w:X→ℝ} (hw:∀ᵐx∂μ,0<w x)
    (e:Lp ℝ 2 μ) (he:e=ᵐ[μ]fun x=>statePower p (w x)) (k:Lp ℝ ∞ μ):
    ‖boundedDirections μ e k‖^2=∫x,(w x)^(p+1)*(k x)^2∂μ:=by
  rw[L2_norm_sq_of_ae μ _ (boundedDirections_ae μ e k)]
  apply integral_congr_ae
  filter_upwards [he,hw] with x hx hp
  rw[hx,mul_pow,statePower_sq hp]

theorem statePower_direction_inner {p:ℝ} {w:X→ℝ} (hw:∀ᵐx∂μ,0<w x)
    (e:Lp ℝ 2 μ) (he:e=ᵐ[μ]fun x=>statePower p (w x)) (k:Lp ℝ ∞ μ):
    inner ℝ e (boundedDirections μ e k)=∫x,(w x)^(p+1)*k x∂μ:=by
  rw[L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedDirections_ae μ e k,he,hw] with x hx he hp
  rw[Real.inner_apply,hx,he]
  calc
    statePower p (w x)*(statePower p (w x)*k x)=statePower p (w x)^2*k x:=by ring
    _=_:=by rw[statePower_sq hp]

theorem rootPower_on_direction {p:ℝ} {w:X→ℝ} (hw:∀ᵐx∂μ,0<w x)
    (hr:MemLp (fun x=>rootPower p (w x)) ∞ μ)
    (e:Lp ℝ 2 μ) (he:e=ᵐ[μ]fun x=>statePower p (w x)) (k:Lp ℝ ∞ μ)
    (f:Lp ℝ 2 μ) (hf:f=ᵐ[μ]fun x=>(w x)^p*k x):
    mulL2 μ (fun x=>rootPower p (w x)) hr (boundedDirections μ e k)=Real.sqrt p • f:=by
  apply Lp.ext
  filter_upwards [mulL2_ae μ _ hr (boundedDirections μ e k),boundedDirections_ae μ e k,
    he,hw,hf,Lp.coeFn_smul (Real.sqrt p) f] with x hm hd he hp hf hs
  simp only[hm,hd,he,hs,Pi.smul_apply,smul_eq_mul,hf]
  rw[←mul_assoc,rootPower_mul_statePower hp,mul_assoc]

end PlanarArxiv.GroundStateEnergy
