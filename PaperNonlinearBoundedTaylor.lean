import NonlinearScalarTaylor
import LinearTestingSourceBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace PlanarArxiv.Construction
open RadialPower.Residual RadialPower.LinearInverse RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem bounded_size {Ω : Set E} {f : E→ℝ}
    (hf : BddAbove ((fun x => |f x|) '' Ω)) :
    0 ≤ starGauge Ω (fun _ => 1) f ∧ ∀ x∈Ω,|f x| ≤ starGauge Ω (fun _ => 1) f := by
  have hle (x : E) (hx : x∈Ω) : |f x| ≤ starGauge Ω (fun _ => 1) f := by
    simpa only [starGauge,div_one] using (le_csSup hf ⟨x,hx,rfl⟩)
  refine ⟨?_,hle⟩
  by_cases he : Ω.Nonempty
  · obtain ⟨x,hx⟩ := he
    exact (abs_nonneg _).trans (hle x hx)
  · have heq : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp he
    simp [starGauge,heq]

private theorem bounded_difference {Ω : Set E} {f g : E→ℝ}
    (hf : BddAbove ((fun x => |f x|) '' Ω))
    (hg : BddAbove ((fun x => |g x|) '' Ω)) :
    BddAbove ((fun x => |f x-g x|) '' Ω) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hh : |f x-g x| ≤ |f x|+|g x| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (f x) 0 (g x)
  exact hh.trans (add_le_add (hA ⟨x,hx,rfl⟩) (hB ⟨x,hx,rfl⟩))

private theorem component_size_properties {Ω : Set E} {u v : E→ℝ}
    (hu : BddAbove ((fun x => |u x|) '' Ω))
    (hv : BddAbove ((fun x => |v x|) '' Ω)) :
    0 ≤ starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ∧
    ∀x∈Ω,|u x|+|v x| ≤ starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v := by
  exact ⟨add_nonneg (bounded_size hu).1 (bounded_size hv).1,
    fun x hx => add_le_add ((bounded_size hu).2 x hx) ((bounded_size hv).2 x hx)⟩

/-- Taylor's theorem yields the original sum of separate weighted suprema.
The genuine pointwise second derivative bound is an explicit local interface. -/
theorem bounded_weighted_scalar_pair_quadratic {Ω:Set E} 
    {F G:ℝ→ℝ} {b c w u v:E→ℝ} {D R:ℝ} (hD:0 ≤ D) (hR:0 ≤ R)
    (hw:∀x∈Ω,0 < w x) (hF:Differentiable ℝ F) (hG:Differentiable ℝ G)
    (hF':Differentiable ℝ (deriv F)) (hG':Differentiable ℝ (deriv G))
    (hsecond:∀x∈Ω,∀t:ℝ,|t| ≤ R→
      |deriv (deriv F) (b x+t)| ≤ D*w x ∧ |deriv (deriv G) (c x+t)| ≤ D*w x)
    (hu:BddAbove ((fun x => |u x|) '' Ω)) (hv:BddAbove ((fun x => |v x|) '' Ω))
    (hsmall:starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤ R) :
    starGauge Ω w (fun x=>scalarNonlinearRemainder F (b x) (u x))+
      starGauge Ω w (fun x=>scalarNonlinearRemainder G (c x) (v x)) ≤
        2*D*(starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v)^2 := by
  let M:=starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v
  have hM:=component_size_properties hu hv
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

theorem bounded_weighted_scalar_pair_lipschitz {Ω:Set E} 
    {F G:ℝ→ℝ} {b c w u v u' v':E→ℝ} {D R:ℝ} (hD:0 ≤ D) (hR:0 ≤ R)
    (hw:∀x∈Ω,0 < w x) (hF:Differentiable ℝ F) (hG:Differentiable ℝ G)
    (hF':Differentiable ℝ (deriv F)) (hG':Differentiable ℝ (deriv G))
    (hsecond:∀x∈Ω,∀t:ℝ,|t| ≤ R→
      |deriv (deriv F) (b x+t)| ≤ D*w x ∧ |deriv (deriv G) (c x+t)| ≤ D*w x)
    (hu:BddAbove ((fun x => |u x|) '' Ω)) (hv:BddAbove ((fun x => |v x|) '' Ω))
    (hu':BddAbove ((fun x => |u' x|) '' Ω)) (hv':BddAbove ((fun x => |v' x|) '' Ω))
    (hsmall:starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤ R)
    (hsmall':starGauge Ω (fun _=>1) u'+starGauge Ω (fun _=>1) v' ≤ R) :
    starGauge Ω w (fun x=>scalarNonlinearRemainder F (b x) (u x)-scalarNonlinearRemainder F (b x) (u' x))+
      starGauge Ω w (fun x=>scalarNonlinearRemainder G (c x) (v x)-scalarNonlinearRemainder G (c x) (v' x)) ≤
        2*D*R*(starGauge Ω (fun _=>1) (fun x=>u x-u' x)+starGauge Ω (fun _=>1) (fun x=>v x-v' x)) := by
  let M:=starGauge Ω (fun _=>1) (fun x=>u x-u' x)+starGauge Ω (fun _=>1) (fun x=>v x-v' x)
  have hM:=component_size_properties (bounded_difference hu hu') (bounded_difference hv hv')
  have hpair:∀x∈Ω,|u x|+|v x| ≤ R:=fun x hx=>
    ((component_size_properties hu hv).2 x hx).trans hsmall
  have hpair':∀x∈Ω,|u' x|+|v' x| ≤ R:=fun x hx=>
    ((component_size_properties hu' hv').2 x hx).trans hsmall'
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

end PlanarArxiv.Construction
