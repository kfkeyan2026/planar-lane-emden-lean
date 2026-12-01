import RadialComplexExponentialBounds
import RadialComplexVolterraLinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

def Solution.sourceMajorant {s : ℝ} (sol : Solution s) (r : ℝ) : ℝ :=
  Real.exp (sol.u r)+Real.exp (sol.v r)

theorem Solution.sourceMajorant_continuous {s : ℝ} (sol : Solution s) :
    ContinuousOn sol.sourceMajorant (Ici 0) :=
  (Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).add
    (Real.continuous_exp.comp_continuousOn sol.equation_v.continuous)

theorem Solution.sourceMajorant_nonneg {s : ℝ} (sol : Solution s) (r : ℝ) :
    0 ≤ sol.sourceMajorant r := by dsimp [Solution.sourceMajorant]; positivity

theorem Solution.sourceMajorant_integrable {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*sol.sourceMajorant r) (Ioi 0) := by
  have hi := sol.weighted_sources_integrable hs
  apply (hi.1.add hi.2).congr_fun _ measurableSet_Ioi
  intro r _
  dsimp [Solution.sourceMajorant]
  ring

/-- Transfer a genuine exponential logarithmic moment to any continuous
weight bounded above by a fixed multiple of the logarithmic weight. -/
theorem weighted_exp_moment_transfer {u w : ℝ → ℝ} {M e d : ℝ} (n : ℕ)
    (hu : ContinuousOn u (Ici 0)) (hw : ContinuousOn w (Ici 0))
    (hw0 : ∀ r ≥ 0, 0 ≤ w r) (hM : 0 ≤ M) (hd : 0 ≤ d) (hde : d*M ≤ e)
    (hbound : ∀ r ≥ 0, w r ≤ M*radialLogWeight r)
    (hi : IntegrableOn (fun r => radialSourceWeight r*(radialLogWeight r)^n*
      Real.exp (u r+e*radialLogWeight r)) (Ioi 0)) :
    IntegrableOn (fun r => radialSourceWeight r*(w r)^n*Real.exp (u r+d*w r)) (Ioi 0) := by
  have hc : ContinuousOn (fun r => radialSourceWeight r*(w r)^n*Real.exp (u r+d*w r)) (Ioi 0) :=
    ((radialSourceWeight_continuous.continuousOn.mul (hw.pow n)).mul
      (Real.continuous_exp.comp_continuousOn (hu.add (continuousOn_const.mul hw)))).mono
      Ioi_subset_Ici_self
  apply (hi.const_mul (M^n)).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hwp := pow_le_pow_left₀ (hw0 r hr.le) (hbound r hr.le) n
  have hexp : Real.exp (u r+d*w r) ≤ Real.exp (u r+e*radialLogWeight r) := by
    apply Real.exp_le_exp.mpr
    have hh := (mul_le_mul_of_nonneg_left (hbound r hr.le) hd).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hde (radialLogWeight_pos hr.le).le)
    linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
    (mul_nonneg (radialSourceWeight_nonneg hr.le) (pow_nonneg (hw0 r hr.le) n)) (Real.exp_pos _).le)]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hwp (radialSourceWeight_nonneg hr.le))
    hexp (Real.exp_pos _).le (mul_nonneg (radialSourceWeight_nonneg hr.le)
      (pow_nonneg (mul_nonneg hM (radialLogWeight_pos hr.le).le) n))
  convert! hh using 1
  rw [mul_pow]
  ring

/-- The actual finite-mass solution supplies one positive function-space
radius controlling every order of the nonlinear exponential perturbation. -/
theorem Solution.global_weight_exponential_moments {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ,
      IntegrableOn (fun r => radialSourceWeight r*(globalLogWeight sol.sourceMajorant r)^n*
        Real.exp (sol.u r+d*globalLogWeight sol.sourceMajorant r)) (Ioi 0) ∧
      IntegrableOn (fun r => radialSourceWeight r*(globalLogWeight sol.sourceMajorant r)^n*
        Real.exp (sol.v r+d*globalLogWeight sol.sourceMajorant r)) (Ioi 0) := by
  obtain ⟨e,he,hi⟩ := sol.all_log_moments hs
  let M := Real.exp (2*(∫ r in Ioi 0,radialSourceWeight r*radialLogWeight r*sol.sourceMajorant r))
  have hM : 0 < M := Real.exp_pos _
  have hbound (r : ℝ) (hr : 0 ≤ r) : globalLogWeight sol.sourceMajorant r ≤ M*radialLogWeight r :=
    (globalLogWeight_comparable (fun t _ => sol.sourceMajorant_nonneg t)
      (sol.sourceMajorant_integrable hs) hr).2
  refine ⟨e/M,div_pos he hM,?_⟩
  intro n
  have hde : e/M*M ≤ e := by rw [div_mul_cancel₀ _ hM.ne']
  have hw0 := fun r (hr : 0 ≤ r) => (globalLogWeight_pos sol.sourceMajorant hr).le
  have hwc := globalLogWeight_continuousOn sol.sourceMajorant_continuous
  exact ⟨weighted_exp_moment_transfer n sol.equation_u.continuous hwc hw0 hM.le
      (div_pos he hM).le hde hbound (hi n).1,
    weighted_exp_moment_transfer n sol.equation_v.continuous hwc hw0 hM.le
      (div_pos he hM).le hde hbound (hi n).2⟩

end RadialShooting

#print axioms RadialShooting.Solution.sourceMajorant_integrable
#print axioms RadialShooting.weighted_exp_moment_transfer
#print axioms RadialShooting.Solution.global_weight_exponential_moments
