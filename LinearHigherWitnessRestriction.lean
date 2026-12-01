import LinearHigherWitnessOperations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem witnessAtExponent_restrict {u : E → ℝ} {Ω U : Set E} {p : ℝ≥0∞}
    (hU : IsOpen U) (hsub : U ⊆ Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : WitnessAtExponent p w) : WitnessAtExponent p (w.restrict hU hsub) :=
  ⟨hw.1.mono_measure (Measure.restrict_mono_set volume hsub),
    fun i => (hw.2 i).mono_measure (Measure.restrict_mono_set volume hsub)⟩

theorem secondWitnessAtExponent_restrict {u : E → ℝ} {Ω U : Set E} {p : ℝ≥0∞}
    (hU : IsOpen U) (hsub : U ⊆ Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : SecondWitnessAtExponent p w) :
    SecondWitnessAtExponent p (w.restrict hU hsub) := by
  refine ⟨witnessAtExponent_restrict hU hsub w hw.1,?_⟩
  intro i
  obtain ⟨wd,hd⟩ := hw.2 i
  exact ⟨wd.restrict hU hsub,witnessAtExponent_restrict hU hsub wd hd⟩

theorem secondWitnessAtExponent_congr_ae {u v : E → ℝ} {Ω : Set E} {p : ℝ≥0∞}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hw : SecondWitnessAtExponent p w)
    (he : u =ᵐ[volume.restrict Ω] v) :
    SecondWitnessAtExponent p (sobolevRepresentativeWitness w he) :=
  ⟨⟨hw.1.1.ae_eq he,hw.1.2⟩,hw.2⟩

theorem witnessAtExponent_of_same_function {u : E → ℝ} {Ω : Set E}
    {p : ℝ≥0∞} (hΩ : IsOpen Ω)
    (w v : DeGiorgi.MemW1pWitness 2 u Ω) (hv : WitnessAtExponent p v) :
    WitnessAtExponent p w := by
  refine ⟨hv.1,?_⟩
  intro i
  exact (hv.2 i).ae_eq ((v.isWeakGrad i).ae_eq hΩ (w.isWeakGrad i)
    ((v.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num)))

/-- Changing the first H2 witness changes no a.e. weak derivative, so the
higher integrability belongs to the original specified witness as well. -/
theorem secondWitnessAtExponent_of_same_function {u : E → ℝ} {Ω : Set E}
    {p : ℝ≥0∞} (hΩ : IsOpen Ω)
    (w v : DeGiorgi.MemW1pWitness 2 u Ω) (hv : SecondWitnessAtExponent p v) :
    SecondWitnessAtExponent p w := by
  have he (i : Fin 2) : (fun x => v.weakGrad x i) =ᵐ[volume.restrict Ω]
      (fun x => w.weakGrad x i) :=
    (v.isWeakGrad i).ae_eq hΩ (w.isWeakGrad i)
      ((v.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
      ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  refine ⟨⟨hv.1.1,fun i => (hv.1.2 i).ae_eq (he i)⟩,?_⟩
  intro i
  obtain ⟨vd,hd⟩ := hv.2 i
  exact ⟨sobolevRepresentativeWitness vd (he i),⟨hd.1.ae_eq (he i),hd.2⟩⟩

end RadialPower.ProjectedLinear
