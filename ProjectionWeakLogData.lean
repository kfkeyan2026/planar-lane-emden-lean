import ProjectionLogBoundaryDatum
import ProjectionWeakPhysicalDirichlet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionWeak
open ProjectionSpatial

/-- A genuine weak harmonic replacement for the logarithmic Green boundary
datum. The boundary equality asserted here concerns its smooth lifting;
the replacement has an actual H01 difference, not a claimed classical trace. -/
theorem weak_logarithmic_replacement_exists {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (ξ : Plane) {d : ℝ} (hd : 0 < d) (hball : Metric.ball ξ d ⊆ Ω) :
    ∃ H : Plane → ℝ, IsWeakHarmonic Ω H ∧
      DeGiorgi.MemW01p 2 (fun x => H x-logBoundaryDatum ξ d hd x) Ω ∧
      EqOn (logBoundaryDatum ξ d hd)
        (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) ∧
      ∀ G : Plane → ℝ, IsWeakHarmonic Ω G →
        DeGiorgi.MemW01p 2 (fun x => G x-logBoundaryDatum ξ d hd x) Ω →
        H =ᵐ[volume.restrict Ω] G := by
  obtain ⟨H,hH,htrace,hunique⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hΩb
    (logBoundaryDatum_contDiff ξ hd 1)
  exact ⟨H,hH,htrace,logBoundaryDatum_eq_on_boundary hΩ hd hball,hunique⟩

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.weak_logarithmic_replacement_exists
