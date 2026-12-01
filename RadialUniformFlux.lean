import RadialMassCoordinateBasic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem radialMass_mono_on {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {R : ℝ} (hR : 0 ≤ R) (hfg : ∀ r ∈ Icc 0 R, f r ≤ g r) :
    radialMass f R ≤ radialMass g R := by
  apply intervalIntegral.integral_mono_on hR
    ((continuousOn_id.mul hf).mono (fun _ h => h.1) |>.intervalIntegrable_of_Icc hR)
    ((continuousOn_id.mul hg).mono (fun _ h => h.1) |>.intervalIntegrable_of_Icc hR)
  intro r hr
  exact mul_le_mul_of_nonneg_left (hfg r hr) hr.1

/-- A single radius works for every initial value in an interval. The
radius is obtained from actual endpoint masses and the proved ordering. -/
theorem exists_uniform_entire_flux (family : ∀ s, Solution s) {l u m : ℝ}
    (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hA : m < shootingMassA family u) (hB : m < shootingMassB family l) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s ∈ Icc l u,
      m < -R*(family s).du R ∧ m < -R*(family s).dv R := by
  have hlimA : Tendsto (radialMass (fun r => Real.exp ((family u).v r))) atTop
      (𝓝 (shootingMassA family u)) := by
    change Tendsto (fun R => ∫ r in 0..R, r*Real.exp ((family u).v r)) atTop _
    simpa only [id_eq,shootingMassA] using intervalIntegral_tendsto_integral_Ioi 0 hu.2 tendsto_id
  have hlimB : Tendsto (radialMass (fun r => Real.exp ((family l).u r))) atTop
      (𝓝 (shootingMassB family l)) := by
    change Tendsto (fun R => ∫ r in 0..R, r*Real.exp ((family l).u r)) atTop _
    simpa only [id_eq,shootingMassB] using intervalIntegral_tendsto_integral_Ioi 0 hl.1 tendsto_id
  have hev : ∀ᶠ R in atTop, 1 ≤ R ∧
      m < radialMass (fun r => Real.exp ((family u).v r)) R ∧
      m < radialMass (fun r => Real.exp ((family l).u r)) R :=
    (eventually_ge_atTop (1:ℝ)).and
      ((hlimA.eventually (eventually_gt_nhds hA)).and
        (hlimB.eventually (eventually_gt_nhds hB)))
  obtain ⟨R,hR,hRA,hRB⟩ := hev.exists
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  refine ⟨R,hR,?_⟩
  intro s hs
  have hmA := radialMass_mono_on
    (Real.continuous_exp.comp_continuousOn (family u).equation_v.continuous)
    (Real.continuous_exp.comp_continuousOn (family s).equation_v.continuous)
    hR0 (fun r hr => Real.exp_le_exp.mpr (solution_family_order_le family hs.2 hr.1).2)
  have hmB := radialMass_mono_on
    (Real.continuous_exp.comp_continuousOn (family l).equation_u.continuous)
    (Real.continuous_exp.comp_continuousOn (family s).equation_u.continuous)
    hR0 (fun r hr => Real.exp_le_exp.mpr (solution_family_order_le family hs.1 hr.1).1)
  have hfA := (family s).negative_equation_u.flux hR0
  have hfB := (family s).negative_equation_v.flux hR0
  have heA : -R*(family s).du R=radialMass (fun r => Real.exp ((family s).v r)) R := by
    simpa only [neg_mul,mul_neg,radialMass] using hfA
  have heB : -R*(family s).dv R=radialMass (fun r => Real.exp ((family s).u r)) R := by
    simpa only [neg_mul,mul_neg,radialMass] using hfB
  rw [heA,heB]
  exact ⟨hRA.trans_le hmA,hRB.trans_le hmB⟩

end RadialShooting

#print axioms RadialShooting.radialMass_mono_on
#print axioms RadialShooting.exists_uniform_entire_flux
