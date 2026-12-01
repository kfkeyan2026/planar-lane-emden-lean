import NonlinearPhysicalScaling
import NonlinearPhysicalSecondDerivative
import NonlinearWeightedTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem physicalNonlinearRemainder_eq_scalar {p:ℝ} (hp:1 < p) (b h:ℝ) :
    physicalNonlinearRemainder p b h=scalarNonlinearRemainder (fun t:ℝ=>(max t 0)^p) b h := by
  simp only [physicalNonlinearRemainder,scalarNonlinearRemainder,deriv_positive_part_power hp]

theorem physicalNonlinearRemainder_of_nonneg (p b h:ℝ) (hb:0 ≤ b) :
    physicalNonlinearRemainder p b h=(max (b+h) 0)^p-b^p-p*b^(p-1)*h := by
  rw [physicalNonlinearRemainder,max_eq_left hb]

/-- The two literal weighted nonlinear bounds, with the sum of separate
component suprema. No positivity is required of the corrected arguments. -/
structure NonlinearRemainderEstimates (Ω:Set E) (w b c:E→ℝ) (p q C C₀:ℝ) : Prop where
  quadratic : ∀R:ℝ,0 < R→R ≤ C₀/p→∀u v:E→ℝ,
    ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
    starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤ R→
    starGauge Ω w (fun x=>physicalNonlinearRemainder p (b x) (u x))+
      starGauge Ω w (fun x=>physicalNonlinearRemainder q (c x) (v x)) ≤
        C*p*(starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v)^2
  lipschitz : ∀R:ℝ,0 < R→R ≤ C₀/p→∀u v u' v':E→ℝ,
    ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
    ContinuousOn u' (closure Ω) → ContinuousOn v' (closure Ω) →
    starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤ R→
    starGauge Ω (fun _=>1) u'+starGauge Ω (fun _=>1) v' ≤ R→
    starGauge Ω w (fun x=>physicalNonlinearRemainder p (b x) (u x)-physicalNonlinearRemainder p (b x) (u' x))+
      starGauge Ω w (fun x=>physicalNonlinearRemainder q (c x) (v x)-physicalNonlinearRemainder q (c x) (v' x)) ≤
        C*p*R*(starGauge Ω (fun _=>1) (fun x=>u x-u' x)+starGauge Ω (fun _=>1) (fun x=>v x-v' x))

theorem nonlinearRemainderEstimates_of_second_bound {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w b c:E→ℝ} {p q D C₀:ℝ} (hp:2 < p) (hq:2 < q) (hD:0 ≤ D)
    (hw:∀x∈Ω,0 < w x)
    (hsecond:∀x∈Ω,∀t:ℝ,|t| ≤ C₀/p→
      |deriv (deriv (fun t:ℝ=>(max t 0)^p)) (b x+t)| ≤ D*p*w x ∧
      |deriv (deriv (fun t:ℝ=>(max t 0)^q)) (c x+t)| ≤ D*p*w x) :
    NonlinearRemainderEstimates Ω w b c p q (2*D) C₀ := by
  have hF:=positive_part_power_differentiable_twice hp
  have hG:=positive_part_power_differentiable_twice hq
  have hDp:0 ≤ D*p:=mul_nonneg hD (by linarith)
  constructor
  · intro R hR hRC u v hu hv hsmall
    simp_rw [physicalNonlinearRemainder_eq_scalar (show 1 < p by linarith),
      physicalNonlinearRemainder_eq_scalar (show 1 < q by linarith)]
    have hh:=weighted_scalar_pair_quadratic hb hDp hR.le hw hF.1 hG.1 hF.2 hG.2
      (fun x hx t ht=>hsecond x hx t (ht.trans hRC)) hu hv hsmall
    simpa only [mul_assoc] using hh
  · intro R hR hRC u v u' v' hu hv hu' hv' hsmall hsmall'
    simp_rw [physicalNonlinearRemainder_eq_scalar (show 1 < p by linarith),
      physicalNonlinearRemainder_eq_scalar (show 1 < q by linarith)]
    have hh:=weighted_scalar_pair_lipschitz hb hDp hR.le hw hF.1 hG.1 hF.2 hG.2
      (fun x hx t ht=>hsecond x hx t (ht.trans hRC)) hu hv hu' hv' hsmall hsmall'
    simpa only [mul_assoc] using hh

end RadialPower.Residual
