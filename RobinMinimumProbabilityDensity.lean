import RobinMinimumKernelProbability
import AllPathSourceRobinProbabilityTests

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.RobinMinimum
open NormalizedBoundary AllPathSourceRobin

theorem actual_product_probability_integral (D : Domain)
    {u v : Plane → ℝ} (hu : ContinuousOn u (closure D.region))
    (hv : ContinuousOn v (closure D.region))
    (hu0 : ∀x∈D.region,0<u x) (hv0 : ∀x∈D.region,0<v x)
    {p q : ℝ} (hp : 0<p) (hq : 0<q)
    (K : Plane × Plane → ℝ) (hK : Measurable K) {C : ℝ} (hb : ∀z,‖K z‖ ≤ C) :
    (∫z:closure D.region × closure D.region,K ((z.1:Plane),(z.2:Plane))
      ∂((domainPowerClosureProbability D u hu hu0 q hq : Measure (closure D.region)).prod
        (domainPowerClosureProbability D v hv hv0 p hp : Measure (closure D.region)))) =
    (∫x in D.region,∫y in D.region,K (x,y)*(v y)^p*(u x)^q)/
      ((∫x in D.region,(v x)^p)*(∫x in D.region,(u x)^q)) := by
  let μ := (domainPowerClosureProbability D u hu hu0 q hq : Measure (closure D.region))
  let ν := (domainPowerClosureProbability D v hv hv0 p hp : Measure (closure D.region))
  let F := fun z:closure D.region × closure D.region => ((z.1:Plane),(z.2:Plane))
  have hF : Continuous F := by dsimp [F];fun_prop
  have hi : Integrable (fun z => K (F z)) (μ.prod ν) :=
    (integrable_const C).mono' (hK.comp hF.measurable).aestronglyMeasurable
      (Eventually.of_forall fun z=>hb (F z))
  change (∫z,K (F z) ∂μ.prod ν)=_
  rw [integral_prod _ hi]
  have hinner (x : Plane) : (∫y:closure D.region,K (x,(y:Plane)) ∂ν) =
      ∫y in D.region,K (x,y)*((v y)^p/(∫w in D.region,(v w)^p)) :=
    domain_power_probability_integral D hv hv0 hp (fun y=>K (x,y))
  change (∫x:closure D.region,(∫y:closure D.region,K ((x:Plane),(y:Plane)) ∂ν) ∂μ)=_
  simp_rw [hinner]
  rw [domain_power_probability_integral D hu hu0 hq
    (fun x=>∫y in D.region,K (x,y)*((v y)^p/(∫w in D.region,(v w)^p)))]
  calc
    (∫x in D.region,(∫y in D.region,K (x,y)*((v y)^p/(∫w in D.region,(v w)^p)))*
        ((u x)^q/(∫w in D.region,(u w)^q))) =
      ∫x in D.region,∫y in D.region,(K (x,y)*(v y)^p*(u x)^q)/
        ((∫w in D.region,(v w)^p)*(∫w in D.region,(u w)^q)) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change (∫y in D.region,K (x,y)*((v y)^p/(∫w in D.region,(v w)^p)))*
        ((u x)^q/(∫w in D.region,(u w)^q)) = _
      calc
        _ = ∫y in D.region,(K (x,y)*((v y)^p/(∫w in D.region,(v w)^p)))*
            ((u x)^q/(∫w in D.region,(u w)^q)) := by rw [integral_mul_const]
        _ = _ := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro y
          simp only [div_eq_mul_inv,mul_inv_rev]
          ring
    _ = _ := by simp_rw [integral_div]

end PlanarPDE.RobinMinimum
