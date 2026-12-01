import RadialC2FromSmoothSource
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace RadialShooting

/-- The actual radial mass quotient has joint continuity at radius zero,
by its integral on the fixed unit interval. -/
theorem massAverage_radial_joint_continuous
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → ℝ → ℝ)
    (hf : Continuous (fun z : X × E => f z.1 ‖z.2‖)) :
    Continuous (fun z : X × E => massAverage (f z.1) ‖z.2‖) := by
  have hi : Continuous (fun z : (X × E) × ℝ =>
      z.2 * f z.1.1 ‖z.2 • z.1.2‖) :=
    continuous_snd.mul (hf.comp
      (continuous_fst.fst.prodMk (continuous_snd.smul continuous_fst.snd)))
  have hh := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z : X × E => fun t : ℝ => t * f z.1 ‖t • z.2‖)
    hi (0 : ℝ) 1 (μ := volume)
  have heq : (fun z : X × E => massAverage (f z.1) ‖z.2‖) =
      (fun z : X × E => ∫ t in (0 : ℝ)..1, t * f z.1 ‖t • z.2‖) := by
    funext z
    rw [massAverage_radial_eq_integral]
    simp only [DifferentialGeometry.Integral.radialIntegral, pow_one, smul_eq_mul]
  rw [heq]
  exact hh

theorem massAverage_radial_joint_continuousOn
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set X} (f : X → ℝ → ℝ)
    (hf : ContinuousOn (fun z : X × E => f z.1 ‖z.2‖) (U ×ˢ univ)) :
    ContinuousOn (fun z : X × E => massAverage (f z.1) ‖z.2‖) (U ×ˢ univ) := by
  have hfr : Continuous (fun z : U × E => f z.1 ‖z.2‖) := by
    exact hf.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property, mem_univ _⟩)
  have hm := massAverage_radial_joint_continuous (fun a : U => f a) hfr
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun z : U ×ˢ (univ : Set E) =>
      ((⟨z.1.1, z.2.1⟩ : U), z.1.2)) :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  exact hm.comp hmap

end RadialShooting
