import CommonConcentrationUniformMass
import CommonConcentrationFiniteCover

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PlanarPDE.CommonConcentration
open GreenQuotient EnergyGrowth LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

def localizationRemainder (Ω : Set Plane) (R ρ : ℝ) : ℝ :=
  (max (Real.log (R/ρ)) 0/(2*Real.pi))*(max (volume.real Ω) 1)^2

theorem localizationRemainder_nonneg (Ω : Set Plane) (R ρ : ℝ) :
    0 ≤ localizationRemainder Ω R ρ := by
  unfold localizationRemainder
  positivity

/-- Actual local Young estimates for every measurable source and observation
region, with a far-field constant independent of p, q and the solution. -/
theorem actual_normalized_local_estimates (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ closure D.region, ∀ y ∈ closure D.region, ‖x-y‖ < R) ∧
      ∀ {p q : ℝ}, 2 ≤ p → 2 ≤ q → ∀ Z : Solution D p q,
      let E := solutionEnergy Z
      let c := E^(p/(p+1))
      let f := D.region.indicator (fun x => (Z.v x)^p/c)
      let U := fun x => Z.u x/c
      let C := lpNorm (logKernel R) (ENNReal.ofReal (1/(1/(p+1)+1/(q+1)))) volume
      E^(-(1-(1/(p+1)+1/(q+1)))) ≤ C ∧
      ∀ (A T : Set Plane), MeasurableSet A → MeasurableSet T → T ⊆ D.region →
      ∀ ρ > 0, (∀ x ∈ T, ∀ y ∈ D.region \ A, ρ ≤ ‖x-y‖) →
      lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict T) ≤
        C*lpNorm f (ENNReal.ofReal ((p+1)/p)) (volume.restrict (D.region ∩ A)) +
          localizationRemainder D.region R ρ := by
  obtain ⟨R,hR,hdiam,hactual⟩ := actual_normalized_source_potential D hg
  refine ⟨R,hR,hdiam,?_⟩
  intro p q hp hq Z
  dsimp only
  obtain ⟨hpot,hglobal⟩ := hactual hp hq Z
  refine ⟨hglobal,?_⟩
  intro A T hA hT hsub ρ hρ hfar
  obtain ⟨_hE,hfm,hf0,hfi,hfr,_hfnorm,hUL,_hnU,_hfpower⟩ :=
    actual_normalized_energy_source D hg hp hq Z
  obtain ⟨hr,hs,hh,hrs,hhs,he⟩ := original_young_exponents hp hq
  have hΩfin : volume D.region ≠ ∞ :=
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hTfin : volume T ≠ ∞ := ne_top_of_le_ne_top hΩfin (measure_mono hsub)
  have hULt := hUL.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hl := localized_logarithmic_potential_lpNorm D.isOpen.measurableSet hA hT hTfin
    hR hρ (zero_lt_one.trans_le hr) hh hs hrs hhs he hfm hfi
    (fun y _ => hf0 y) hfr hULt.aestronglyMeasurable hfar
    (fun x hx => (hpot x (hsub hx)).1) (fun x hx => (hpot x (hsub hx)).2)
  have hmass := actual_normalized_source_mass D hg hp hq Z
  have hfarbound := localization_far_term_uniform hΩfin hsub hs.le
    (show 0 ≤ max (Real.log (R/ρ)) 0/(2*Real.pi) by positivity) hmass
  dsimp only [localizationRemainder]
  linarith [hl.2]

/-- Finite spatial covers preserve the sharp coefficient of every local
source norm. The only loss is card(I)^(1/s), which tends to one. -/
theorem normalized_finite_cover_estimate
    {I : Type*} [Fintype I] {Ω : Set Plane} (hΩ : MeasurableSet Ω)
    (c : I → Plane) (ρ : I → ℝ)
    (hcover : ∀ x ∈ Ω, ∃ i, x ∈ ball (c i) (ρ i))
    {U : Plane → ℝ} {s C a B : ℝ} (hs : 0 < s)
    (hbudget : 0 ≤ C*a+B)
    (hU : MemLp U (ENNReal.ofReal s) (volume.restrict Ω))
    (hlocal : ∀ i, lpNorm U (ENNReal.ofReal s)
      (volume.restrict (Ω ∩ ball (c i) (ρ i))) ≤ C*a+B) :
    lpNorm U (ENNReal.ofReal s) (volume.restrict Ω) ≤
      (Fintype.card I : ℝ)^(1/s)*(C*a+B) := by
  apply finite_cover_lpNorm_le volume hΩ (fun i => Ω ∩ ball (c i) (ρ i))
    (fun _ => hΩ.inter measurableSet_ball) (fun _ => inter_subset_left)
    ?_ hs hbudget hU hlocal
  intro x hx
  obtain ⟨i,hi⟩ := hcover x hx
  exact mem_iUnion.mpr ⟨i,hx,hi⟩

end PlanarPDE.CommonConcentration
