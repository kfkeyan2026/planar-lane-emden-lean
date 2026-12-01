import ProjectionClassicalPatchGluing
import ProjectionTangentialGlobalDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Genuine H01 zero extension keeps its actual weak gradient when the
function and that same gradient have a higher integrability exponent.
No higher-exponent zero-trace assertion is assumed. -/
def upgradedZeroExtensionWitness {Ω : Set V} (hΩ : IsOpen Ω) {u : V → ℝ}
    (hu : DeGiorgi.MemH01 u Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    {p : ℝ≥0∞} (hf : MemLp u p (volume.restrict Ω))
    (hG : ∀ j, MemLp (fun x => w.weakGrad x j) p (volume.restrict Ω)) :
    DeGiorgi.MemW1pWitness p (Ω.indicator u) univ where
  memLp := by
    simpa only [Measure.restrict_univ] using
      (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hf
  weakGrad := (zeroExtendedWitness hΩ hu w).weakGrad
  weakGrad_component_memLp j := by
    simpa only [Measure.restrict_univ, zeroExtendedWitness_component] using
      (memLp_indicator_iff_restrict hΩ.measurableSet).mpr (hG j)
  isWeakGrad := (zeroExtendedWitness hΩ hu w).isWeakGrad

@[simp] theorem upgradedZeroExtensionWitness_component {Ω : Set V} (hΩ : IsOpen Ω)
    {u : V → ℝ} (hu : DeGiorgi.MemH01 u Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    {p : ℝ≥0∞} (hf : MemLp u p (volume.restrict Ω))
    (hG : ∀ j, MemLp (fun x => w.weakGrad x j) p (volume.restrict Ω))
    (x : V) (j : Fin d) :
    (upgradedZeroExtensionWitness hΩ hu w hf hG).weakGrad x j =
      Ω.indicator (fun y => w.weakGrad y j) x := rfl

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- A continuous representative of the genuine zero extension forces the
same continuous interior representative to vanish on the actual flat
boundary. The conclusion is a pointwise trace, obtained from both open sides. -/
theorem boundary_zero_of_continuous_zeroExtension_representative
    {U : Set V} (hU : IsOpen U) {f u v : V → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (huf : u =ᵐ[volume.restrict (U ∩ {x : V | 0 < x 1})] f)
    (hvf : v =ᵐ[volume.restrict U] ({x : V | 0 < x 1}.indicator f)) :
    EqOn u (fun _ => 0) (U ∩ {x : V | x 1 = 0}) := by
  have hp : IsOpen {x : V | 0 < x 1} := isOpen_lt continuous_const (by fun_prop)
  have hn : IsOpen {x : V | x 1 < 0} := isOpen_lt (by fun_prop) continuous_const
  have hva : v =ᵐ[volume.restrict (U ∩ {x : V | 0 < x 1})] f := by
    have ha : v =ᵐ[volume.restrict (U ∩ {x : V | 0 < x 1})]
        ({x : V | 0 < x 1}.indicator f) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hvf
    filter_upwards [ha,ae_restrict_mem (hU.inter hp).measurableSet] with x hx hxs
    rw [hx, indicator_of_mem hxs.2]
  have he := Measure.eqOn_open_of_ae_eq (huf.trans hva.symm) (hU.inter hp)
    hu.continuousOn hv.continuousOn
  have hvn : v =ᵐ[volume.restrict (U ∩ {x : V | x 1 < 0})] (fun _ => 0) := by
    have ha : v =ᵐ[volume.restrict (U ∩ {x : V | x 1 < 0})]
        ({x : V | 0 < x 1}.indicator f) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hvf
    filter_upwards [ha,ae_restrict_mem (hU.inter hn).measurableSet] with x hx hxs
    rw [hx, indicator_of_notMem (by
      change ¬ 0 < x 1
      have hh : x 1 < 0 := hxs.2
      linarith)]
  have hz := Measure.eqOn_open_of_ae_eq hvn (hU.inter hn)
    hv.continuousOn continuous_const.continuousOn
  intro x hx
  have hclp : x ∈ closure {y : V | 0 < y 1} := by
    rw [closure_open_halfSpace]
    exact le_of_eq hx.2.symm
  have hcln : x ∈ closure {y : V | y 1 < 0} := by
    let T : V → ℝ := fun y => y 1
    change x ∈ closure (T ⁻¹' Iio 0)
    rw [← (PiLp.isOpenMap_apply 2 (fun _ : Fin 2 => ℝ) 1).preimage_closure_eq_closure_preimage
      (by fun_prop), closure_Iio]
    exact le_of_eq hx.2
  exact (he.closure hu hv (hU.inter_closure ⟨hx.1,hclp⟩)).trans
    (hz.closure hv continuous_const (hU.inter_closure ⟨hx.1,hcln⟩))

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
