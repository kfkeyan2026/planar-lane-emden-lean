import SignedGreenSmoothHarmonicActual
import ProjectionClassicalHarmonicUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A classical harmonic representative with the actual smooth lifting trace
inherits the genuine variational trace. No H01 premise is required: construct
the weak lifting first and identify its representative by harmonic uniqueness. -/
theorem harmonic_smooth_trace_memH01 {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {H F : E → ℝ} (hH : ContinuousOn H (closure Ω))
    (hHharm : HarmonicOnNhd H Ω) (hF : ContDiff ℝ 4 F)
    (htrace : EqOn H F (frontier Ω)) :
    IsWeakHarmonic Ω H ∧ DeGiorgi.MemH01 (fun x => H x-F x) Ω ∧
      ContDiffOn ℝ 2 H (closure Ω) := by
  obtain ⟨H₀,hw,ht,hc,hh,hbnd⟩ := smooth_classical_harmonic_replacement_exists hΩ hb hgraph hF
  have he : EqOn H H₀ (closure Ω) := harmonic_unique_on_closure hΩ hb hH hc.continuousOn
    hHharm hh (fun x hx => (htrace hx).trans (hbnd hx).symm)
  have hae : H₀ =ᵐ[volume.restrict Ω] H := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact (he (subset_closure hx)).symm
  refine ⟨smooth_weak_harmonic_congr_ae hw hae,memH01_of_ae ht ?_,hc.congr he⟩
  filter_upwards [hae] with x hx
  exact congrArg (fun a => a-F x) hx

end RadialPower.Transport

