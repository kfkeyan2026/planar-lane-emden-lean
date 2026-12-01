import RadialKernelAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem radial_mass_bounded {f : ℝ → ℝ} (_hc : ContinuousOn f (Ici 0))
    (hf : ∀ r ≥ 0, 0 ≤ f r) (hi : IntegrableOn (fun r => r*f r) (Ioi 0))
    {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ radialMass f R ∧ radialMass f R ≤ ∫ r in Ioi 0,r*f r := by
  constructor
  · exact intervalIntegral.integral_nonneg hR (fun r hr => mul_nonneg hr.1 (hf r hr.1))
  · change (∫ r in 0..R,r*f r) ≤ _
    rw [intervalIntegral.integral_of_le hR]
    exact setIntegral_mono_set hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg hr.le (hf r hr.le))
      (Filter.Eventually.of_forall (fun r hr => hr.1))

theorem dilation_bounded {s : ℝ} (sol : Solution s) (hi : FiniteMass sol) :
    ∃ C : ℝ, ∀ r ≥ 0, |dilationU sol r| ≤ C ∧ |dilationV sol r| ≤ C := by
  let a := ∫ r in Ioi 0,r*Real.exp (sol.v r)
  let b := ∫ r in Ioi 0,r*Real.exp (sol.u r)
  refine ⟨2+|a|+|b|,?_⟩
  intro r hr
  have hu := radial_mass_bounded (f := fun t => Real.exp (sol.v t)) (Real.continuous_exp.comp_continuousOn sol.equation_v.continuous)
    (fun t _ => (Real.exp_pos _).le) hi.2 hr
  have hv := radial_mass_bounded (f := fun t => Real.exp (sol.u t)) (Real.continuous_exp.comp_continuousOn sol.equation_u.continuous)
    (fun t _ => (Real.exp_pos _).le) hi.1 hr
  have hea : radialMass (fun t => Real.exp (sol.v t)) r ≤ |a| := hu.2.trans (le_abs_self a)
  have heb : radialMass (fun t => Real.exp (sol.u t)) r ≤ |b| := hv.2.trans (le_abs_self b)
  dsimp [dilationU,dilationV,evenRadialMass]
  rw [abs_of_nonneg hr]
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_of_nonneg hu.1]
    norm_num
    linarith [abs_nonneg b]
  · apply (abs_sub _ _).trans
    rw [abs_of_nonneg hv.1]
    norm_num
    linarith [abs_nonneg a]

theorem RadialKernelSolution.bounded_is_dilation {s : ℝ} {sol : Solution s}
    (F : RadialKernelSolution sol) (L : LinearizedSolution sol) (hi : FiniteMass sol)
    (hb : ∃ M : ℝ, ∀ r ≥ 0, |F.phi r| ≤ M ∧ |F.psi r| ≤ M) :
    ∃ c : ℝ, ∀ r ≥ 0,
      F.phi r = c*(2+r*sol.du r) ∧ F.psi r = c*(2+r*sol.dv r) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨C,hC⟩ := dilation_bounded sol hi
  have hp : Tendsto L.P atTop atTop := L.equation_P.tendsto_atTop_of_source_pos
    (fun t ht => mul_pos (Real.exp_pos _) (L.strict.2.2 t ht).2.1)
  have he : F.phi 0-F.psi 0=0 := by
    by_contra hn
    have hpos : 0 < |F.phi 0-F.psi 0| := abs_pos.mpr hn
    let K := (M+|F.psi 0/2| * C)/|F.phi 0-F.psi 0|
    have hev : ∀ᶠ r : ℝ in atTop, 0 ≤ r ∧ K+1 < L.P r :=
      (eventually_ge_atTop (0:ℝ)).and (hp.eventually (eventually_gt_atTop (K+1)))
    obtain ⟨r,hr,hPr⟩ := hev.exists
    have hrep := (F.representation L r hr).1
    have hab : |(F.phi 0-F.psi 0)*L.P r| ≤ M+|F.psi 0/2| * C := by
      calc
        _ = |F.phi r-(F.psi 0/2)*dilationU sol r| := by rw [hrep]; ring_nf
        _ ≤ |F.phi r|+|(F.psi 0/2)*dilationU sol r| := abs_sub _ _
        _ ≤ M+|F.psi 0/2| * C := by
          rw [abs_mul]
          exact add_le_add (hM r hr).1
            (mul_le_mul_of_nonneg_left (hC r hr).1 (abs_nonneg _))
    rw [abs_mul] at hab
    have hPbound : |L.P r| ≤ K := (le_div_iff₀ hpos).mpr (by nlinarith)
    linarith [le_abs_self (L.P r)]
  refine ⟨F.psi 0/2,?_⟩
  intro r hr
  have hh := F.representation L r hr
  rw [he,zero_mul,add_zero,zero_mul,sub_zero] at hh
  rw [(dilation_values sol hr).1,(dilation_values sol hr).2] at hh
  exact hh

end RadialShooting

#print axioms RadialShooting.radial_mass_bounded
#print axioms RadialShooting.dilation_bounded
#print axioms RadialShooting.RadialKernelSolution.bounded_is_dilation
