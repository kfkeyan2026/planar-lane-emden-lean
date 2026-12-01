import RadialVectorODE
import Mathlib.Analysis.Calculus.DSlope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace PlanarRadial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial source with its removable center value. The divided slope
supplies the second derivative at zero, without any continuity premise on B or h. -/
noncomputable def regularRadialSource (z : ℝ → E) (r : ℝ) : E :=
  deriv (deriv z) r+dslope (deriv z) 0 r

lemma regularRadialSource_eq {z : ℝ → E} (hz0 : deriv z 0=0) {r : ℝ} (hr : r ≠ 0) :
    regularRadialSource z r=deriv (deriv z) r+r⁻¹ • deriv z r := by
  simp only [regularRadialSource,dslope_of_ne _ hr,slope,hz0,vsub_eq_sub,sub_zero]

lemma classical_radial_slope_continuous {z : ℝ → E}
    (hz : ∀ r ≥ 0, ContDiffAt ℝ 2 z r) : ContinuousOn (deriv z) (Ici 0) := by
  intro r hr
  exact ((hz r hr).derivWithin (by norm_num : (0:ℕ∞ω)+1≤2)).continuousAt.continuousWithinAt

lemma regularRadialSource_continuous {z : ℝ → E}
    (hz : ∀ r ≥ 0, ContDiffAt ℝ 2 z r) : ContinuousOn (regularRadialSource z) (Ici 0) := by
  have hd2 : ContinuousOn (deriv (deriv z)) (Ici 0) := by
    intro r hr
    exact (((hz r hr).derivWithin (by norm_num : (1:ℕ∞ω)+1≤2)).derivWithin
      (by norm_num : (0:ℕ∞ω)+1≤1)).continuousAt.continuousWithinAt
  have hds : ContinuousOn (dslope (deriv z) 0) (Ici 0) := by
    intro r hr
    by_cases hr0 : r=0
    · subst r
      apply (continuousAt_dslope_same.mpr _).continuousWithinAt
      exact ((hz 0 le_rfl).derivWithin (by norm_num : (1:ℕ∞ω)+1≤2)).differentiableAt (by norm_num)
    · exact (continuousWithinAt_dslope_of_ne hr0).mpr (classical_radial_slope_continuous hz r hr)
  exact hd2.add hds

theorem classical_radial_flux_volterra [CompleteSpace E] {z : ℝ → E}
    (hz : ∀ r ≥ 0, ContDiffAt ℝ 2 z r) (hz0 : deriv z 0=0) :
    (∀ r ≥ 0, r • deriv z r=∫ t in 0..r,t • regularRadialSource z t) ∧
    (∀ r > 0, z r=z 0+∫ t in 0..r,(t*Real.log (r/t)) • regularRadialSource z t) := by
  have hf := regularRadialSource_continuous hz
  have hdc := classical_radial_slope_continuous hz
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt z (deriv z t) t :=
    ((hz t ht).differentiableAt (by norm_num)).hasDerivAt
  have hde (t : ℝ) (ht : 0 < t) :
      HasDerivAt (deriv z) (regularRadialSource z t-t⁻¹ • deriv z t) t := by
    rw [regularRadialSource_eq hz0 ht.ne',add_sub_cancel_right]
    exact (((hz t ht.le).derivWithin (by norm_num : (1:ℕ∞ω)+1≤2)).differentiableAt (by norm_num)).hasDerivAt
  exact ⟨fun r hr => radial_vector_flux hdc hf hde hr,
    fun r hr => radial_vector_volterra (fun r hr => (hz r hr).continuousAt.continuousWithinAt) hdc hf hd hde hr⟩

end PlanarRadial

#print axioms PlanarRadial.regularRadialSource_continuous
#print axioms PlanarRadial.classical_radial_flux_volterra
