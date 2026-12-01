import FiniteExpansionCentralPotentialChart
import FiniteExpansionCentralSourceContinuity
import SourceCentralRatioUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem centralPotential_joint_deriv_eventually (d : ComplexPotentialData)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {Γ : P×ℝ → SquaredProfileParameter} (hΓ : ContDiffAt ℝ 1 Γ 0) (hzero : Γ 0=0) :
    ∀ᶠ z : P×ℝ in 𝓝 0, deriv (fun τ => d.squaredPotential (Γ (z.1,τ))) z.2=
      d.banachPotential (fun r => Complex.ofReal
        (deriv (fun τ => d.squaredSource (Γ (z.1,τ)) r) z.2)) := by
  obtain ⟨ε,hε,hh⟩ := d.squaredPotential_local_deriv hK hbase hη₀ hupper
  have hn : ∀ᶠ z : P×ℝ in 𝓝 0, ‖Γ z‖ < ε := by
    have hε' : ‖Γ 0‖ < ε := by rw [hzero,norm_zero]; exact hε
    exact hΓ.continuousAt.norm.eventually (Iio_mem_nhds hε')
  filter_upwards [hΓ.eventually (by simp),hn] with z hz hzn
  exact hh (hz.comp (f := fun τ : ℝ => (z.1,τ)) z.2
    (contDiffAt_const.prodMk contDiffAt_id)) hzn

theorem centralSource_joint_continuousOn_eventually (d : ComplexPotentialData)
    {Γ : P×ℝ → SquaredProfileParameter}
    (hΓ : ContDiffAt ℝ 1 Γ 0) (hzero : Γ 0=0) :
    ∀ᶠ z : P×ℝ in 𝓝 0, ContinuousOn
      (fun r => deriv (fun τ => d.squaredSource (Γ (z.1,τ)) r) z.2) (Ici 0) := by
  have hsmall : ∀ᶠ z : P×ℝ in 𝓝 0, (Γ z).1^2 < 1 := by
    have hc := hΓ.continuousAt.fst.pow 2
    have hb : (Γ 0).1^2 < 1 := by rw [hzero]; norm_num
    exact hc.eventually (Iio_mem_nhds hb)
  filter_upwards [hΓ.eventually (by simp),hsmall] with z hz hs
  have hd : DifferentiableAt ℝ (fun τ => Γ (z.1,τ)) z.2 :=
    (hz.comp (f := fun τ : ℝ => (z.1,τ)) z.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  exact d.squaredSource_curve_deriv_continuousOn hd hs

end RadialShooting.ComplexPotentialData

namespace RadialPower
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem deriv_of_local_affine_equation_at {f g : ℝ → E} {c w : E} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : (fun τ => f τ+g τ-c-τ • w) =ᶠ[𝓝 x] (fun _ => 0)) :
    deriv f x+deriv g x=w := by
  have hd := ((hf.hasDerivAt.add hg.hasDerivAt).sub_const c).sub
    ((hasDerivAt_id x).smul_const w)
  have hd' : HasDerivAt (fun _ : ℝ => (0:E)) (deriv f x+deriv g x-w) x := by
    simpa only [one_smul] using hd.congr_of_eventuallyEq he.symm
  have hh := hd'.unique (hasDerivAt_const x (0:E))
  exact sub_eq_zero.mp hh

end RadialPower

#print axioms RadialShooting.ComplexPotentialData.centralPotential_joint_deriv_eventually
#print axioms RadialShooting.ComplexPotentialData.centralSource_joint_continuousOn_eventually
#print axioms RadialPower.deriv_of_local_affine_equation_at

