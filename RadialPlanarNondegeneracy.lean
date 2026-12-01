import RadialNondegeneracy
import RadialLaplacian
import RadialProfile

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

abbrev KernelPlane := EuclideanSpace ℝ (Fin 2)

def EntireRadial (w : KernelPlane → ℝ) : Prop :=
  ∀ x y, ‖x‖=‖y‖ → w x=w y

theorem entire_radial_eq_ray {w : KernelPlane → ℝ} (hrad : EntireRadial w)
    {e : KernelPlane} (he : ‖e‖=1) (x : KernelPlane) :
    w x=rayProfile w e ‖x‖ :=
  hrad x (‖x‖ • e) (norm_ray he (norm_nonneg x)).symm

theorem entire_radial_ode_of_pde {w : KernelPlane → ℝ} {f : ℝ → ℝ}
    {e : KernelPlane} (he : ‖e‖=1) (hC2 : ∀ x, ContDiffAt ℝ 2 w x)
    (hrad : EntireRadial w)
    (hPDE : ∀ x, -Laplacian.laplacian w x=f ‖x‖) {r : ℝ} (hr : 0<r) :
    -(deriv (deriv (rayProfile w e)) r+deriv (rayProfile w e) r/r)=f r := by
  have hnorm : ‖r • e‖=r := norm_ray he hr.le
  have hne : r • e ≠ 0 := by
    intro hz
    have hz' : r=0 := by simpa only [hz,norm_zero] using hnorm.symm
    exact hr.ne' hz'
  have heq : w=(fun y => rayProfile w e ‖y‖) := funext (entire_radial_eq_ray hrad he)
  have hprof : ContDiffAt ℝ 2 (rayProfile w e) ‖r • e‖ := by
    rw [hnorm]
    exact (hC2 (r • e)).comp r (by fun_prop)
  have hp := hPDE (r • e)
  conv_lhs at hp => arg 1; rw [heq]
  rw [RadialLaplacian.laplacian_radial hne hprof,hnorm] at hp
  exact hp

/-- Proposition 2.7 in the original plane-PDE setting. Both Laplacians are
genuine Euclidean Laplacians. One-dimensional equations are derived, and
the radial profiles inherit their centre regularity from planar C2 data. -/
theorem manuscript_planar_radial_nondegeneracy {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution)
    (phi psi : KernelPlane → ℝ)
    (hphi : ∀ x, ContDiffAt ℝ 2 phi x) (hpsi : ∀ x, ContDiffAt ℝ 2 psi x)
    (hrphi : EntireRadial phi) (hrpsi : EntireRadial psi)
    (hp : ∀ x, -Laplacian.laplacian phi x=Real.exp ((globalSolution s).v ‖x‖)*psi x)
    (hq : ∀ x, -Laplacian.laplacian psi x=Real.exp ((globalSolution s).u ‖x‖)*phi x)
    (hb : ∃ M : ℝ, ∀ x, |phi x| ≤ M ∧ |psi x| ≤ M) :
    ∃ c : ℝ, ∀ x,
      phi x=c*(2+‖x‖*deriv (globalSolution s).u ‖x‖) ∧
      psi x=c*(2+‖x‖*deriv (globalSolution s).v ‖x‖) := by
  let e : KernelPlane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  have hpr : ∀ r > 0, -(deriv (deriv (rayProfile phi e)) r+deriv (rayProfile phi e) r/r)=
      Real.exp ((globalSolution s).v r)*rayProfile psi e r := by
    intro r hr
    apply entire_radial_ode_of_pde he hphi hrphi (f := fun t => Real.exp ((globalSolution s).v t)*rayProfile psi e t) _ hr
    intro x
    rw [hp x,entire_radial_eq_ray hrpsi he x]
  have hqr : ∀ r > 0, -(deriv (deriv (rayProfile psi e)) r+deriv (rayProfile psi e) r/r)=
      Real.exp ((globalSolution s).u r)*rayProfile phi e r := by
    intro r hr
    apply entire_radial_ode_of_pde he hpsi hrpsi (f := fun t => Real.exp ((globalSolution s).u t)*rayProfile phi e t) _ hr
    intro x
    rw [hq x,entire_radial_eq_ray hrphi he x]
  have hcphi : ∀ r ≥ 0, ContDiffAt ℝ 2 (rayProfile phi e) r :=
    fun r _ => (hphi (r • e)).comp r (by fun_prop)
  have hcpsi : ∀ r ≥ 0, ContDiffAt ℝ 2 (rayProfile psi e) r :=
    fun r _ => (hpsi (r • e)).comp r (by fun_prop)
  have hbr : ∃ M : ℝ, ∀ r ≥ 0, |rayProfile phi e r|≤M ∧ |rayProfile psi e r|≤M := by
    obtain ⟨M,hM⟩ := hb
    exact ⟨M,fun r _ => hM (r • e)⟩
  obtain ⟨c,hc⟩ := classical_radial_nondegeneracy hs (rayProfile phi e) (rayProfile psi e)
    hcphi hcpsi hpr hqr hbr
  refine ⟨c,?_⟩
  intro x
  rw [entire_radial_eq_ray hrphi he x,entire_radial_eq_ray hrpsi he x]
  exact hc ‖x‖ (norm_nonneg x)

end RadialShooting

#print axioms RadialShooting.entire_radial_eq_ray
#print axioms RadialShooting.entire_radial_ode_of_pde
#print axioms RadialShooting.manuscript_planar_radial_nondegeneracy
