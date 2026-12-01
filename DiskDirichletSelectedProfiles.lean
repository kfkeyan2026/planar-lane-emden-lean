import DiskDirichletSelectedParameters
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem shooting_family_variable_radius_continuousAt {α : Type*} [TopologicalSpace α]
    {p q s r : α → ℝ} (hp : ∀ z, 1 < p z) (hq : ∀ z, 1 < q z) (hr : ∀ z, 0 ≤ r z)
    (family : ∀ z, Solution (p z) (q z) (s z)) {z₀ : α}
    (hcp : ContinuousAt p z₀) (hcq : ContinuousAt q z₀) (hcs : ContinuousAt s z₀)
    (hcr : ContinuousAt r z₀) :
    ContinuousAt (fun z => (family z).u (r z)) z₀ ∧
    ContinuousAt (fun z => (family z).v (r z)) z₀ := by
  let R := r z₀+1
  have hR : 0 ≤ R := by dsimp [R]; linarith [hr z₀]
  have hnearR := hcr.eventually (Iio_mem_nhds (show r z₀ < R by dsimp [R]; linarith))
  have hbaseU : ContinuousAt (fun z => (family z₀).u (r z)) z₀ :=
    ((family z₀).equation_u.derivative (r z₀) (hr z₀)).continuousAt.comp hcr
  have hbaseV : ContinuousAt (fun z => (family z₀).v (r z)) z₀ :=
    ((family z₀).equation_v.derivative (r z₀) (hr z₀)).continuousAt.comp hcr
  let e : RadialLaplacian.Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ z in 𝓝 z₀,
      |(family z).u (r z)-(family z₀).u (r z)|+|(family z).v (r z)-(family z₀).v (r z)| < ε := by
    filter_upwards [hnearR,shooting_family_C2_continuousAt hp hq family hcp hcq hcs hR ε hε] with z hzR hz
    have hn : ‖r z • e‖=r z := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr z),he,mul_one]
    have hv := pairC2Distance_value_le (family z₀) (family z) (r z • e)
    rw [hn] at hv
    exact hv.trans_lt (hz (r z • e) (by rw [hn]; exact hzR.le))
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall (ε/2) (by linarith),Metric.tendsto_nhds.mp hbaseU (ε/2) (by linarith)] with z hz hb
    rw [Real.dist_eq] at hb ⊢
    have hh := abs_sub_le ((family z).u (r z)) ((family z₀).u (r z)) ((family z₀).u (r z₀))
    linarith [abs_nonneg ((family z).v (r z)-(family z₀).v (r z))]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall (ε/2) (by linarith),Metric.tendsto_nhds.mp hbaseV (ε/2) (by linarith)] with z hz hb
    rw [Real.dist_eq] at hb ⊢
    have hh := abs_sub_le ((family z).v (r z)) ((family z₀).v (r z)) ((family z₀).v (r z₀))
    linarith [abs_nonneg ((family z).u (r z)-(family z₀).u (r z))]

abbrev UnitRadius := Icc (0:ℝ) 1

def selectedProfileU (z : Exponents) (r : ℝ) : ℝ :=
  selectedAmplitudeU z*(shooting z (selectedParameter z)).u (selectedRadius z*r)
def selectedProfileV (z : Exponents) (r : ℝ) : ℝ :=
  selectedAmplitudeV z*(shooting z (selectedParameter z)).v (selectedRadius z*r)
def selectedSlopeU (z : Exponents) (r : ℝ) : ℝ :=
  selectedAmplitudeU z*selectedRadius z*(shooting z (selectedParameter z)).du (selectedRadius z*r)
def selectedSlopeV (z : Exponents) (r : ℝ) : ℝ :=
  selectedAmplitudeV z*selectedRadius z*(shooting z (selectedParameter z)).dv (selectedRadius z*r)
def selectedSourceU (z : Exponents) (r : ℝ) : ℝ :=
  selectedAmplitudeU z*(selectedRadius z)^2*(-positivePower (exponentP z) ((shooting z (selectedParameter z)).v (selectedRadius z*r)))
def selectedSourceV (z : Exponents) (r : ℝ) : ℝ :=
  selectedAmplitudeV z*(selectedRadius z)^2*(-positivePower (exponentQ z) ((shooting z (selectedParameter z)).u (selectedRadius z*r)))

theorem selected_equations (z : Exponents) :
    RegularEquation (selectedProfileU z) (selectedSlopeU z) (selectedSourceU z) ∧
    RegularEquation (selectedProfileV z) (selectedSlopeV z) (selectedSourceV z) :=
  ⟨regular_scale (shooting z (selectedParameter z)).equation_u (selectedAmplitudeU z) (selected_radius_spec z).1,
    regular_scale (shooting z (selectedParameter z)).equation_v (selectedAmplitudeV z) (selected_radius_spec z).1⟩

theorem selected_initial_slopes (z : Exponents) : selectedSlopeU z 0=0 ∧ selectedSlopeV z 0=0 := by
  simp [selectedSlopeU,selectedSlopeV,(shooting z (selectedParameter z)).initial_du,
    (shooting z (selectedParameter z)).initial_dv]

theorem selected_source_remainders (z : Exponents) :
    (∃ M, ∀ r ≥ 0, |selectedSourceU z r-selectedSourceU z 0| ≤ M*r^2) ∧
    (∃ M, ∀ r ≥ 0, |selectedSourceV z r-selectedSourceV z 0| ≤ M*r^2) := by
  have hh := (shooting z (selectedParameter z)).source_quadratic_remainders z.2.1 z.2.2
  exact ⟨⟨_,scaled_source_remainder hh.1 (selectedAmplitudeU z) (selected_radius_spec z).1⟩,
    ⟨_,scaled_source_remainder hh.2 (selectedAmplitudeV z) (selected_radius_spec z).1⟩⟩

theorem continuous_selected_unscaled :
    Continuous (fun a : Exponents × UnitRadius =>
      (shooting a.1 (selectedParameter a.1)).u (selectedRadius a.1*(a.2:ℝ))) ∧
    Continuous (fun a : Exponents × UnitRadius =>
      (shooting a.1 (selectedParameter a.1)).v (selectedRadius a.1*(a.2:ℝ))) := by
  have hc (a : Exponents × UnitRadius) := shooting_family_variable_radius_continuousAt
    (fun z : Exponents × UnitRadius => z.1.2.1) (fun z : Exponents × UnitRadius => z.1.2.2)
    (r:=fun z : Exponents × UnitRadius => selectedRadius z.1*(z.2:ℝ))
    (fun z => mul_nonneg (selected_radius_spec z.1).1.le z.2.2.1)
    (fun z : Exponents × UnitRadius => shooting z.1 (selectedParameter z.1))
    (z₀:=a) (continuous_exponentP.continuousAt.comp continuousAt_fst)
    (continuous_exponentQ.continuousAt.comp continuousAt_fst)
    (continuous_selectedParameter.continuousAt.comp continuousAt_fst)
    ((continuous_selectedRadius.continuousAt.comp continuousAt_fst).mul
      (continuous_subtype_val.continuousAt.comp continuousAt_snd))
  exact ⟨continuous_iff_continuousAt.mpr (fun a => (hc a).1),
    continuous_iff_continuousAt.mpr (fun a => (hc a).2)⟩

theorem continuous_selected_profiles :
    Continuous (fun a : Exponents × UnitRadius => selectedProfileU a.1 a.2) ∧
    Continuous (fun a : Exponents × UnitRadius => selectedProfileV a.1 a.2) :=
  ⟨(continuous_selected_amplitudes.1.comp continuous_fst).mul continuous_selected_unscaled.1,
    (continuous_selected_amplitudes.2.comp continuous_fst).mul continuous_selected_unscaled.2⟩

theorem continuous_selected_sources :
    Continuous (fun a : Exponents × UnitRadius => selectedSourceU a.1 a.2) ∧
    Continuous (fun a : Exponents × UnitRadius => selectedSourceV a.1 a.2) := by
  have hP : Continuous (fun a : Exponents × UnitRadius => positivePower (exponentP a.1)
      ((shooting a.1 (selectedParameter a.1)).v (selectedRadius a.1*(a.2:ℝ)))) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have he : (fun z : Exponents × UnitRadius => positivePower (exponentP z.1)
        ((shooting z.1 (selectedParameter z.1)).v (selectedRadius z.1*(z.2:ℝ)))) =
      (fun z => PowerParameter.positivePowerLog 0
        ((shooting z.1 (selectedParameter z.1)).v (selectedRadius z.1*(z.2:ℝ)),exponentP z.1)) :=
      funext (fun z => positivePower_eq_logZero (lt_trans zero_lt_one z.1.2.1) _)
    rw [he]
    exact (PowerParameter.positivePowerLog_continuousAt 0 (x:=((shooting a.1 (selectedParameter a.1)).v (selectedRadius a.1*(a.2:ℝ)),exponentP a.1)) (lt_trans zero_lt_one a.1.2.1)).comp
      (f:=fun z : Exponents × UnitRadius => ((shooting z.1 (selectedParameter z.1)).v (selectedRadius z.1*(z.2:ℝ)),exponentP z.1))
      (continuous_selected_unscaled.2.continuousAt.prodMk (continuous_exponentP.continuousAt.comp continuousAt_fst))
  have hQ : Continuous (fun a : Exponents × UnitRadius => positivePower (exponentQ a.1)
      ((shooting a.1 (selectedParameter a.1)).u (selectedRadius a.1*(a.2:ℝ)))) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have he : (fun z : Exponents × UnitRadius => positivePower (exponentQ z.1)
        ((shooting z.1 (selectedParameter z.1)).u (selectedRadius z.1*(z.2:ℝ)))) =
      (fun z => PowerParameter.positivePowerLog 0
        ((shooting z.1 (selectedParameter z.1)).u (selectedRadius z.1*(z.2:ℝ)),exponentQ z.1)) :=
      funext (fun z => positivePower_eq_logZero (lt_trans zero_lt_one z.1.2.2) _)
    rw [he]
    exact (PowerParameter.positivePowerLog_continuousAt 0 (x:=((shooting a.1 (selectedParameter a.1)).u (selectedRadius a.1*(a.2:ℝ)),exponentQ a.1)) (lt_trans zero_lt_one a.1.2.2)).comp
      (f:=fun z : Exponents × UnitRadius => ((shooting z.1 (selectedParameter z.1)).u (selectedRadius z.1*(z.2:ℝ)),exponentQ z.1))
      (continuous_selected_unscaled.1.continuousAt.prodMk (continuous_exponentQ.continuousAt.comp continuousAt_fst))
  exact ⟨((continuous_selected_amplitudes.1.comp continuous_fst).mul
      ((continuous_selectedRadius.comp continuous_fst).pow 2)).mul hP.neg,
    ((continuous_selected_amplitudes.2.comp continuous_fst).mul
      ((continuous_selectedRadius.comp continuous_fst).pow 2)).mul hQ.neg⟩

end DiskRadialFamily
#print axioms DiskRadialFamily.shooting_family_variable_radius_continuousAt
#print axioms DiskRadialFamily.selected_equations
#print axioms DiskRadialFamily.continuous_selected_profiles
#print axioms DiskRadialFamily.continuous_selected_sources


