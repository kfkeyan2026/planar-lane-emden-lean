import RadialPrescribedMassUniqueness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory RadialShooting
open scoped Topology
namespace RadialPower.MatchingExchange

/-- The actual inverse shooting parameter exchanges sign at reciprocal
mass ratio. Both finite masses and the inverse parameter are the existing
constructed radial objects. -/
theorem actual_shape_reciprocal (family : ∀s,RadialShooting.Solution s)
    {κ : ℝ} (hκ : 0<κ) :
    massRatioParameter family (1/κ) = -massRatioParameter family κ := by
  let s := massRatioParameter family κ
  have hs := massRatioParameter_spec family hκ
  have hn := (finite_mass_parameters_symmetric family s).mpr hs.1
  have hm := solution_family_total_mass_swap family s
  have he : shootingMassRatio family (-s)=(shootingMassRatio family s)⁻¹ := by
    change (∫r in Ioi 0,r*Real.exp ((family (-s)).v r))/
      (∫r in Ioi 0,r*Real.exp ((family (-s)).u r))=
      ((∫r in Ioi 0,r*Real.exp ((family s).v r))/
        (∫r in Ioi 0,r*Real.exp ((family s).u r)))⁻¹
    rw [hm.1,hm.2,inv_div]
  apply (massRatioParameter_unique family (one_div_pos.mpr hκ) hn ?_).symm
  rw [he]
  simp only [s,hs.2,one_div]

theorem actual_entire_profile_reciprocal (family : ∀s,RadialShooting.Solution s)
    {κ : ℝ} (hκ : 0<κ) {r : ℝ} (hr : 0≤r) :
    let s := massRatioParameter family κ
    (family (massRatioParameter family (1/κ))).u r=
      (family s).v (Real.exp (-s/2)*r)-s ∧
    (family (massRatioParameter family (1/κ))).v r=
      (family s).u (Real.exp (-s/2)*r)-s := by
  rw [actual_shape_reciprocal family hκ]
  exact solution_family_swap family _ hr

end RadialPower.MatchingExchange
