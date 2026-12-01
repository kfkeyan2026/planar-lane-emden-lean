import LeastEnergyWeakEulerRegularity
import LeastEnergyAttainedIdentification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
namespace PlanarPDE.LeastEnergy
open Actual GreenQuotient RadialPower.ProjectionWeak
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- A supplied genuine normalized weak Euler pair for the actual quotient
produces a least-energy solution, and determines the energy of every least
solution. The existence of that weak pair remains the variational obligation. -/
theorem weak_euler_pair_supplies_least_solution (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) {u v : Plane → ℝ}
    (huc : ContinuousOn u (closure D.region))
    (hvc : ContinuousOn v (closure D.region))
    (hun : ∀ x ∈ D.region, 0 ≤ u x) (hvn : ∀ x ∈ D.region, 0 ≤ v x)
    (hPu : IsH01Poisson D.region (fun x => (v x)^p) u)
    (hPv : IsH01Poisson D.region (fun x =>
      (domainGreenQuotient D hg p q hp hq)^((p+1)/p)*(u x)^q) v)
    (hnorm : (∫ x in D.region, (u x)^(q+1)) = 1) :
    let S := domainGreenQuotient D hg p q hp hq
    let t := S^((p+1)/(p*q-1))
    ∃ w : Solution D p q,
      (∀ x, w.u x = t*u x ∧ w.v x = t^(1/p)*v x) ∧
      ContDiffOn ℝ 1 w.u (closure D.region) ∧
      ContDiffOn ℝ 1 w.v (closure D.region) ∧
      solutionEnergy w = quotientEnergy D hg p q hp hq ∧
      IsLeastEnergy w ∧
      ∀ z : Solution D p q, IsLeastEnergy z →
        solutionEnergy z = quotientEnergy D hg p q hp hq := by
  dsimp only
  have hS := ((original_green_quotient_quantitative D hg).choose_spec.2.1 p q hp hq).1
  obtain ⟨hu1,hv1,A,hAu,hAv⟩ := weak_euler_pair_to_classical D hg hconn hp hq hS
    huc hvc hun hvn hPu hPv hnorm
  let w := A.toSolution hp hq hS
  have he : solutionEnergy w = quotientEnergy D hg p q hp hq :=
    A.toSolution_energy hg hp hq hS
  refine ⟨w,?_,?_,?_,he,A.toSolution_isLeastEnergy D hg hp hq hS,?_⟩
  · intro x
    change _*A.u0 x = _*u x ∧ _*A.v0 x = _*v x
    rw [hAu,hAv]
    exact ⟨rfl,rfl⟩
  · change ContDiffOn ℝ 1 (fun x => _*A.u0 x) (closure D.region)
    rw [hAu]
    exact contDiffOn_const.mul hu1
  · change ContDiffOn ℝ 1 (fun x => _*A.v0 x) (closure D.region)
    rw [hAv]
    exact contDiffOn_const.mul hv1
  · intro z hz
    exact least_energy_eq_quotient_of_attained D hg hp hq ⟨w,he⟩ z hz

end PlanarPDE.LeastEnergy
