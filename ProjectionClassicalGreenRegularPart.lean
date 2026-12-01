import ProjectionClassicalHarmonicReplacement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionWeak RadialPower.ProjectionSpatial
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Existence of the classical logarithmic regular part is derived from the
actual variational replacement and finite-C4 boundary regularity. Uniqueness
is pointwise on the closure among all classical harmonic competitors. -/
theorem classical_logarithmic_regular_part_exists {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {ξ : V} (hξ : ξ ∈ Ω) :
    ∃ H : V → ℝ, ContDiffOn ℝ 2 H (closure Ω) ∧ HarmonicOnNhd H Ω ∧
      EqOn H (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) ∧
      (∀ K : V → ℝ, ContinuousOn K (closure Ω) → HarmonicOnNhd K Ω →
        EqOn K (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) →
        EqOn H K (closure Ω)) ∧
      ∀ (d : ℝ) (hd : 0<d), ball ξ d ⊆ Ω →
        ∀ h : V → ℝ, IsWeakHarmonic Ω h →
          DeGiorgi.MemH01 (fun x => h x-logBoundaryDatum ξ d hd x) Ω →
          H =ᵐ[volume.restrict Ω] h := by
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hΩ ξ hξ
  obtain ⟨h,hh,ht,hdata,_⟩ := weak_logarithmic_replacement_exists hΩ hΩb ξ hd hball
  obtain ⟨H,hH,ha,hb,hHH,_⟩ := finite_C4_classical_harmonic_replacement hΩ hΩb hgraph
    (logBoundaryDatum_contDiff ξ hd 4) hh ht
  have hHb : EqOn H (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) :=
    hb.trans hdata
  have huniq : ∀ K : V → ℝ, ContinuousOn K (closure Ω) → HarmonicOnNhd K Ω →
      EqOn K (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) →
      EqOn H K (closure Ω) := by
    intro K hK hKH hKb
    exact harmonic_unique_on_closure hΩ hΩb hH.continuousOn hK hHH hKH
      (fun x hx => (hHb hx).trans (hKb hx).symm)
  refine ⟨H,hH,hHH,hHb,huniq,?_⟩
  intro e he hbe k hk hkt
  obtain ⟨K,hK,hKa,hKb,hKH,_⟩ := finite_C4_classical_harmonic_replacement hΩ hΩb hgraph
    (logBoundaryDatum_contDiff ξ he 4) hk hkt
  have heq := huniq K hK.continuousOn hKH
    (hKb.trans (logBoundaryDatum_eq_on_boundary hΩ he hbe))
  exact ((heq.mono subset_closure).aeEq_restrict hΩ.measurableSet).trans hKa

/-- A canonical choice of the unique regular harmonic part. Its specification
below includes actual existence, classical regularity and cutoff independence;
no harmonic-function field or boundary estimate is postulated. -/
def greenRegularPart {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (ξ : V) (hξ : ξ ∈ Ω) : V → ℝ :=
  (classical_logarithmic_regular_part_exists hΩ hΩb hgraph hξ).choose

theorem greenRegularPart_spec {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (ξ : V) (hξ : ξ ∈ Ω) :
    let H := greenRegularPart hΩ hΩb hgraph ξ hξ
    ContDiffOn ℝ 2 H (closure Ω) ∧ HarmonicOnNhd H Ω ∧
      EqOn H (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) ∧
      (∀ K : V → ℝ, ContinuousOn K (closure Ω) → HarmonicOnNhd K Ω →
        EqOn K (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) →
        EqOn H K (closure Ω)) ∧
      ∀ (d : ℝ) (hd : 0<d), ball ξ d ⊆ Ω →
        ∀ h : V → ℝ, IsWeakHarmonic Ω h →
          DeGiorgi.MemH01 (fun x => h x-logBoundaryDatum ξ d hd x) Ω →
          H =ᵐ[volume.restrict Ω] h :=
  (classical_logarithmic_regular_part_exists hΩ hΩb hgraph hξ).choose_spec

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
