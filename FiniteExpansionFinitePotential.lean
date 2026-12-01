import FiniteExpansionSquaredEquation
import FinitePowerLocalLimit
import FinitePowerCrossing
import RadialComplexRealProfiles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

theorem PowerSolution.potential_identity {p q s : ℝ} (a : PowerSolution p q s)
    {r : ℝ} (hr : 0 ≤ r) :
    a.u r+evenPotential (fun t => powerSource p (a.v t)) r=s ∧
    a.v r+evenPotential (fun t => powerSource q (a.u t)) r=0 := by
  by_cases hz : r=0
  · simp [hz,evenPotential,radialPotential,a.initial_u,a.initial_v]
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hu := a.negative_equation_u.volterra hp
  have hv := a.negative_equation_v.volterra hp
  rw [←potential_volterra a.negative_equation_u.continuous_source hp,a.initial_u] at hu
  rw [←potential_volterra a.negative_equation_v.continuous_source hp,a.initial_v] at hv
  dsimp [evenPotential]
  rw [abs_of_nonneg hr]
  constructor <;> linarith

end RadialPower

namespace RadialShooting.ComplexPotentialData

theorem powerArgument_of_weighted_difference (d : ComplexPotentialData)
    (f : ℝ → ℝ) (y : LogProfileSpace)
    (hy : ∀ r : Ici (0:ℝ), y r=((f r-d.base r:ℝ):ℂ)/(globalLogWeight d.B r:ℂ))
    {r : ℝ} (hr : 0 ≤ r) : d.powerArgument y r=f r := by
  rw [powerArgument,profileExtend_apply y hr,hy ⟨r,hr⟩]
  have hw := (globalLogWeight_pos d.B hr).ne'
  simp only [←Complex.ofReal_div,Complex.ofReal_re]
  rw [mul_div_cancel₀ _ hw,add_sub_cancel]

theorem squaredPotential_of_power_profile (d : ComplexPotentialData)
    {p t : ℝ} (hp : 0 < p) (ht : t^2=1/p)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (y : LogProfileSpace)
    (hsmall : ‖y‖ ≤ d.radius)
    (hy : ∀ r : Ici (0:ℝ), y r=((f r-d.base r:ℝ):ℂ)/(globalLogWeight d.B r:ℂ))
    (r : Ici (0:ℝ)) :
    d.squaredPotential (t,y) r=(evenPotential (fun x => RadialPower.powerSource p (f x)) r:ℂ)/
      (globalLogWeight d.B r:ℂ) := by
  rw [d.squaredPotential_apply (p := (t,y)) hsmall]
  have he (x : ℝ) (hx : 0 ≤ x) : d.squaredSource (t,y) x=RadialPower.powerSource p (f x) := by
    rw [squaredSource,ht,d.powerArgument_of_weighted_difference f y hy hx,
      RadialPower.parameterPower_inverse_eq_source hp]
  rw [complexEvenPotential_congr (fun x hx => congrArg Complex.ofReal (he x hx))
    (Complex.continuous_ofReal.comp_continuousOn (d.squaredSource_continuousOn (t,y)))
    (Complex.continuous_ofReal.comp_continuousOn
      ((RadialPower.powerSource_continuous hp).comp_continuousOn hf)) r.property,
    complexEvenPotential_ofReal]

theorem squaredPotential_zero_apply (d : ComplexPotentialData) (r : Ici (0:ℝ)) :
    d.squaredPotential 0 r=(evenPotential (fun t => Real.exp (d.base t)) r:ℂ)/
      (globalLogWeight d.B r:ℂ) := by
  rw [show (0:SquaredProfileParameter)=((0:ℝ),(0:LogProfileSpace)) from rfl,
    d.squaredPotential_zero_slice (by simpa only [norm_zero] using d.radius_pos),
    map_zero,d.potential_zero_apply]

end RadialShooting.ComplexPotentialData

#print axioms RadialPower.PowerSolution.potential_identity
#print axioms RadialShooting.ComplexPotentialData.powerArgument_of_weighted_difference
#print axioms RadialShooting.ComplexPotentialData.squaredPotential_of_power_profile
#print axioms RadialShooting.ComplexPotentialData.squaredPotential_zero_apply
