import PaperKSSourceBudget
import PaperMorseScalarForcedForm

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane

/-- Test the two ordinary center tangents against one weighted eigenfunction
at the symmetric endpoint. The two tangent fields may be different. -/
theorem coupled_tangent_eigenfunction_pairing (D:Domain) {a e u v:E→ℝ}
    {lam:ℝ} {ι:Type*} [Fintype ι] (c:ι→ℝ) (Q:ι→E→ℝ)
    (ha:ContinuousOn a (closure D.region)) (he:ContinuousOn e (closure D.region))
    (hu:ContinuousOn u (closure D.region)) (hv:ContinuousOn v (closure D.region))
    (hQ:∀i,ContinuousOn (Q i) (closure D.region))
    (hw:IsH01Poisson D.region (fun x=>lam*(a x*e x)) e)
    (hU:IsH01Poisson D.region (fun x=>a x*v x+∑i,c i*Q i x) u)
    (hV:IsH01Poisson D.region (fun x=>a x*u x+∑i,c i*Q i x) v):
    (lam-1)*(∫x in D.region,a x*e x*(u x+v x))=
      2*∑i,c i*(∫x in D.region,Q i x*e x):=by
  let f:=fun x=>∑i,c i*Q i x
  have integr {g:E→ℝ} (h:ContinuousOn g (closure D.region)):IntegrableOn g D.region:=
    (h.integrableOn_compact D.compact).mono_set subset_closure
  have hf:ContinuousOn f (closure D.region):=continuousOn_finsetSum _ (fun i _=>(hQ i).const_mul _)
  have pair {w t:E→ℝ} (ht:ContinuousOn t (closure D.region))
      (hw':IsH01Poisson D.region (fun x=>a x*t x+f x) w):
      (∫x in D.region,a x*e x*t x)+(∫x in D.region,f x*e x)=
        lam*(∫x in D.region,a x*e x*w x):=by
    have h:=KS.poisson_reciprocal hw' hw
    simp_rw [add_mul] at h
    erw [integral_add (integr ((ha.mul ht).mul he)) (integr (hf.mul he))] at h
    convert! h using 1
    · congr 1
      apply integral_congr_ae
      exact .of_forall fun _=>by simp only [Pi.mul_apply];ring
    · rw [←integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun _=>by ring
  have h₁:=pair hv hU
  have h₂:=pair hu hV
  have hsum:(∫x in D.region,f x*e x)=∑i,c i*(∫x in D.region,Q i x*e x):=by
    simp only [f,Finset.sum_mul,mul_assoc]
    erw [integral_finsetSum _ (fun i _=>integr (((hQ i).mul he).const_mul (c i)))]
    simp only [integral_const_mul,Pi.mul_apply]
  simp_rw [mul_add]
  erw [integral_add (integr ((ha.mul he).mul hu)) (integr ((ha.mul he).mul hv))]
  rw [←hsum]
  simp only [Pi.mul_apply]
  linarith

end PlanarArxiv.GroundStateEnergy
