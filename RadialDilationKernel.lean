import RadialShootingComplete
import RadialEntireMassTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

def evenRadialMass (f : ℝ → ℝ) (r : ℝ) : ℝ := radialMass f |r|

theorem evenRadialMass_derivative_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    HasDerivAt (evenRadialMass f) 0 0 := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun t ht => ht.1))
  apply hasDerivAt_of_quadratic_remainder (C := M)
  intro h hh
  have hb := mass_quadratic_bound ⟨abs_nonneg h,hh⟩
    (by simpa only [Real.norm_eq_abs] using hM)
  simpa [evenRadialMass,radialMass,sq_abs] using hb

theorem evenRadialMass_derivative {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {r : ℝ} (hr : 0 ≤ r) : HasDerivAt (evenRadialMass f) (r*f r) r := by
  by_cases hz : r=0
  · subst r
    simpa only [zero_mul] using evenRadialMass_derivative_zero hf
  have hp : 0<r := lt_of_le_of_ne hr (Ne.symm hz)
  have he : evenRadialMass f =ᶠ[𝓝 r] radialMass f := by
    filter_upwards [Ioi_mem_nhds hp] with t ht
    simp only [evenRadialMass,abs_of_pos (show 0<t from ht)]
  exact (mass_derivative_halfline hf hp).congr_of_eventuallyEq he

def dilationU {s : ℝ} (sol : Solution s) (r : ℝ) : ℝ :=
  2-evenRadialMass (fun t => Real.exp (sol.v t)) r
def dilationV {s : ℝ} (sol : Solution s) (r : ℝ) : ℝ :=
  2-evenRadialMass (fun t => Real.exp (sol.u t)) r
def dilationDU {s : ℝ} (sol : Solution s) (r : ℝ) : ℝ :=
  -r*Real.exp (sol.v |r|)
def dilationDV {s : ℝ} (sol : Solution s) (r : ℝ) : ℝ :=
  -r*Real.exp (sol.u |r|)

theorem dilation_values {s r : ℝ} (sol : Solution s) (hr : 0 ≤ r) :
    dilationU sol r = 2+r*sol.du r ∧ dilationV sol r = 2+r*sol.dv r := by
  have hu := sol.negative_equation_u.flux hr
  have hv := sol.negative_equation_v.flux hr
  dsimp [dilationU,dilationV,evenRadialMass]
  rw [abs_of_nonneg hr,←hu,←hv]
  constructor <;> ring

theorem dilation_equation {s : ℝ} (sol : Solution s) :
    RegularEquation (dilationU sol) (dilationDU sol)
      (fun r => -Real.exp (sol.v r)*dilationV sol r) ∧
    RegularEquation (dilationV sol) (dilationDV sol)
      (fun r => -Real.exp (sol.u r)*dilationU sol r) := by
  have hcu := Real.continuous_exp.comp_continuousOn sol.equation_u.continuous
  have hcv := Real.continuous_exp.comp_continuousOn sol.equation_v.continuous
  have hdu : ∀ r ≥ 0, HasDerivAt (dilationU sol) (dilationDU sol r) r := by
    intro r hr
    convert! (evenRadialMass_derivative hcv hr).const_sub 2 using 1
    simp only [dilationDU,abs_of_nonneg hr,neg_mul,Function.comp_apply]
  have hdv : ∀ r ≥ 0, HasDerivAt (dilationV sol) (dilationDV sol r) r := by
    intro r hr
    convert! (evenRadialMass_derivative hcu hr).const_sub 2 using 1
    simp only [dilationDV,abs_of_nonneg hr,neg_mul,Function.comp_apply]
  have hcU : ContinuousOn (dilationU sol) (Ici 0) :=
    fun r hr => (hdu r hr).continuousAt.continuousWithinAt
  have hcV : ContinuousOn (dilationV sol) (Ici 0) :=
    fun r hr => (hdv r hr).continuousAt.continuousWithinAt
  have hcdU : ContinuousOn (dilationDU sol) (Ici 0) := by
    apply (continuousOn_id.neg.mul hcv).congr
    intro r hr
    change -r*Real.exp (sol.v |r|) = -r*Real.exp (sol.v r)
    rw [abs_of_nonneg (show 0≤r from hr)]
  have hcdV : ContinuousOn (dilationDV sol) (Ici 0) := by
    apply (continuousOn_id.neg.mul hcu).congr
    intro r hr
    change -r*Real.exp (sol.u |r|) = -r*Real.exp (sol.u r)
    rw [abs_of_nonneg (show 0≤r from hr)]
  constructor
  · refine ⟨hcU,hcdU,hcv.neg.mul hcV,hdu,?_⟩
    intro r hr
    have he : dilationDU sol =ᶠ[𝓝 r] (fun t => -t*Real.exp (sol.v t)) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      simp only [dilationDU,abs_of_pos (show 0<t from ht)]
    have hd := ((hasDerivAt_id r).neg.mul (sol.equation_v.derivative r hr.le).exp).congr_of_eventuallyEq he
    convert! hd using 1
    rw [(dilation_values sol hr.le).2]
    simp only [dilationDU,abs_of_pos hr,Pi.neg_apply,id_eq]
    field_simp
    ring
  · refine ⟨hcV,hcdV,hcu.neg.mul hcU,hdv,?_⟩
    intro r hr
    have he : dilationDV sol =ᶠ[𝓝 r] (fun t => -t*Real.exp (sol.u t)) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      simp only [dilationDV,abs_of_pos (show 0<t from ht)]
    have hd := ((hasDerivAt_id r).neg.mul (sol.equation_u.derivative r hr.le).exp).congr_of_eventuallyEq he
    convert! hd using 1
    rw [(dilation_values sol hr.le).1]
    simp only [dilationDV,abs_of_pos hr,Pi.neg_apply,id_eq]
    field_simp
    ring

end RadialShooting

#print axioms RadialShooting.evenRadialMass_derivative_zero
#print axioms RadialShooting.evenRadialMass_derivative
#print axioms RadialShooting.dilation_values
#print axioms RadialShooting.dilation_equation
