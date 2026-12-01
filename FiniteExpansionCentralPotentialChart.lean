import FiniteExpansionLocalPotentialDerivative
import SourceCentralActual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem centralPotential_deriv_eventually (d : ComplexPotentialData)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {Γ : ℝ×ℝ → SquaredProfileParameter} (hΓ : ContDiffAt ℝ 1 Γ 0) (hzero : Γ 0=0) :
    ∀ᶠ z in 𝓝 0, deriv (fun τ => d.squaredPotential (Γ (z.1,τ))) z.2=
      d.banachPotential (fun r => Complex.ofReal (d.centralSource Γ z r)) := by
  obtain ⟨ε,hε,hh⟩ := d.squaredPotential_local_deriv hK hbase hη₀ hupper
  have hn : ∀ᶠ z in 𝓝 0, ‖Γ z‖ < ε := by
    have hε' : ‖Γ 0‖ < ε := by rw [hzero,norm_zero]; exact hε
    exact hΓ.continuousAt.norm.eventually (Iio_mem_nhds hε')
  filter_upwards [hΓ.eventually (by simp),hn] with z hz hzn
  exact hh (hz.comp (f := fun τ : ℝ => (z.1,τ)) z.2
    (contDiffAt_const.prodMk contDiffAt_id)) hzn

end RadialShooting.ComplexPotentialData

namespace RadialPower
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem deriv_of_local_affine_equation {f g : ℝ → E} {c w : E}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (he : (fun τ => f τ+g τ-c-τ • w) =ᶠ[𝓝 0] (fun _ => 0)) :
    deriv f 0+deriv g 0=w := by
  have hd := ((hf.hasDerivAt.add hg.hasDerivAt).sub_const c).sub
    ((hasDerivAt_id (0:ℝ)).smul_const w)
  have hd' : HasDerivAt (fun _ : ℝ => (0:E)) (deriv f 0+deriv g 0-w) 0 := by
    simpa only [one_smul] using hd.congr_of_eventuallyEq he.symm
  have hh := hd'.unique (hasDerivAt_const (0:ℝ) (0:E))
  exact sub_eq_zero.mp hh

end RadialPower

#print axioms RadialShooting.ComplexPotentialData.centralPotential_deriv_eventually
#print axioms RadialPower.deriv_of_local_affine_equation
