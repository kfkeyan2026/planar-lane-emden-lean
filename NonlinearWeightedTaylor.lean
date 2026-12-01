import NonlinearScalarTaylor
import LinearTestingSourceBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.Residual
open RadialPower.LinearInverse RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem component_size_properties {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {u v:E→ℝ} (hu:ContinuousOn u (closure Ω)) (hv:ContinuousOn v (closure Ω)) :
    0 ≤ starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ∧
    ∀x∈Ω,|u x|+|v x| ≤ starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v := by
  have hu':=continuous_datum_starGauge hb hu (w:=fun _=>1) (fun _ _=>le_rfl)
  have hv':=continuous_datum_starGauge hb hv (w:=fun _=>1) (fun _ _=>le_rfl)
  refine ⟨add_nonneg hu'.2.1 hv'.2.1,?_⟩
  intro x hx
  simpa only [mul_one] using add_le_add (hu'.2.2 x hx) (hv'.2.2 x hx)

/-- Taylor's theorem yields the original sum of separate weighted suprema.
The genuine pointwise second derivative bound is an explicit local interface. -/
theorem weighted_scalar_pair_quadratic {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {F G:ℝ→ℝ} {b c w u v:E→ℝ} {D R:ℝ} (hD:0 ≤ D) (hR:0 ≤ R)
    (hw:∀x∈Ω,0 < w x) (hF:Differentiable ℝ F) (hG:Differentiable ℝ G)
    (hF':Differentiable ℝ (deriv F)) (hG':Differentiable ℝ (deriv G))
    (hsecond:∀x∈Ω,∀t:ℝ,|t| ≤ R→
      |deriv (deriv F) (b x+t)| ≤ D*w x ∧ |deriv (deriv G) (c x+t)| ≤ D*w x)
    (hu:ContinuousOn u (closure Ω)) (hv:ContinuousOn v (closure Ω))
    (hsmall:starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤ R) :
    starGauge Ω w (fun x=>scalarNonlinearRemainder F (b x) (u x))+
      starGauge Ω w (fun x=>scalarNonlinearRemainder G (c x) (v x)) ≤
        2*D*(starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v)^2 := by
  let M:=starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v
  have hM:=component_size_properties hb hu hv
  have hbound:∀x∈Ω,
      (|scalarNonlinearRemainder F (b x) (u x)|+
        |scalarNonlinearRemainder G (c x) (v x)|)/w x ≤ D*M^2 := by
    intro x hx
    have huR:|u x| ≤ R:=((le_add_of_nonneg_right (abs_nonneg _)).trans (hM.2 x hx)).trans hsmall
    have hvR:|v x| ≤ R:=((le_add_of_nonneg_left (abs_nonneg _)).trans (hM.2 x hx)).trans hsmall
    have hDu:=scalar_nonlinear_remainder_quadratic hR (mul_nonneg hD (hw x hx).le)
      hF hF' (fun t ht=>(hsecond x hx t ht).1) huR
    have hDv:=scalar_nonlinear_remainder_quadratic hR (mul_nonneg hD (hw x hx).le)
      hG hG' (fun t ht=>(hsecond x hx t ht).2) hvR
    have hs:|u x|^2+|v x|^2 ≤ M^2 := by
      have hsum:|u x|+|v x| ≤ M:=hM.2 x hx
      have hM0:0 ≤ M:=hM.1
      nlinarith [mul_nonneg (abs_nonneg (u x)) (abs_nonneg (v x)),
        abs_nonneg (u x),abs_nonneg (v x)]
    apply (div_le_iff₀ (hw x hx)).mpr
    calc
      _ ≤ D*w x*(|u x|^2+|v x|^2) := by nlinarith [hDu,hDv]
      _ ≤ D*w x*M^2:=mul_le_mul_of_nonneg_left hs (mul_nonneg hD (hw x hx).le)
      _ = _:=by ring
  have hh:=(paired_starGauge_bound (mul_nonneg hD (sq_nonneg M)) hw hbound).2.2
  simpa only [M,mul_assoc] using hh

theorem weighted_scalar_pair_lipschitz {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {F G:ℝ→ℝ} {b c w u v u' v':E→ℝ} {D R:ℝ} (hD:0 ≤ D) (hR:0 ≤ R)
    (hw:∀x∈Ω,0 < w x) (hF:Differentiable ℝ F) (hG:Differentiable ℝ G)
    (hF':Differentiable ℝ (deriv F)) (hG':Differentiable ℝ (deriv G))
    (hsecond:∀x∈Ω,∀t:ℝ,|t| ≤ R→
      |deriv (deriv F) (b x+t)| ≤ D*w x ∧ |deriv (deriv G) (c x+t)| ≤ D*w x)
    (hu:ContinuousOn u (closure Ω)) (hv:ContinuousOn v (closure Ω))
    (hu':ContinuousOn u' (closure Ω)) (hv':ContinuousOn v' (closure Ω))
    (hsmall:starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤ R)
    (hsmall':starGauge Ω (fun _=>1) u'+starGauge Ω (fun _=>1) v' ≤ R) :
    starGauge Ω w (fun x=>scalarNonlinearRemainder F (b x) (u x)-scalarNonlinearRemainder F (b x) (u' x))+
      starGauge Ω w (fun x=>scalarNonlinearRemainder G (c x) (v x)-scalarNonlinearRemainder G (c x) (v' x)) ≤
        2*D*R*(starGauge Ω (fun _=>1) (fun x=>u x-u' x)+starGauge Ω (fun _=>1) (fun x=>v x-v' x)) := by
  let M:=starGauge Ω (fun _=>1) (fun x=>u x-u' x)+starGauge Ω (fun _=>1) (fun x=>v x-v' x)
  have hM:=component_size_properties hb (hu.sub hu') (hv.sub hv')
  have hpair:∀x∈Ω,|u x|+|v x| ≤ R:=fun x hx=>
    ((component_size_properties hb hu hv).2 x hx).trans hsmall
  have hpair':∀x∈Ω,|u' x|+|v' x| ≤ R:=fun x hx=>
    ((component_size_properties hb hu' hv').2 x hx).trans hsmall'
  have hbound:∀x∈Ω,
      (|scalarNonlinearRemainder F (b x) (u x)-scalarNonlinearRemainder F (b x) (u' x)|+
        |scalarNonlinearRemainder G (c x) (v x)-scalarNonlinearRemainder G (c x) (v' x)|)/w x ≤ D*R*M := by
    intro x hx
    have hDu:=scalar_nonlinear_remainder_lipschitz hR (mul_nonneg hD (hw x hx).le)
      hF hF' (fun t ht=>(hsecond x hx t ht).1)
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hpair x hx))
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hpair' x hx))
    have hDv:=scalar_nonlinear_remainder_lipschitz hR (mul_nonneg hD (hw x hx).le)
      hG hG' (fun t ht=>(hsecond x hx t ht).2)
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hpair x hx))
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hpair' x hx))
    apply (div_le_iff₀ (hw x hx)).mpr
    calc
      _ ≤ D*w x*R*(|u x-u' x|+|v x-v' x|) := by nlinarith [hDu,hDv]
      _ ≤ D*w x*R*M:=mul_le_mul_of_nonneg_left (hM.2 x hx)
        (mul_nonneg (mul_nonneg hD (hw x hx).le) hR)
      _ = _:=by ring
  have hh:=(paired_starGauge_bound (mul_nonneg (mul_nonneg hD hR) hM.1) hw hbound).2.2
  simpa only [M,mul_assoc,Pi.sub_def] using hh

end RadialPower.Residual
