import DiskEndpointInnerExactTail
import DiskBoundedPeakExteriorEstimates

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

def physicalMassA (z : Exponents) : ℝ := radialMass (fun r => (selectedProfileV z r)^(exponentP z)) 1
def physicalMassB (z : Exponents) : ℝ := radialMass (fun r => (selectedProfileU z r)^(exponentQ z)) 1
def centralA (z : Exponents) : ℝ := ∫r in Ioi 0,r*powerSource (exponentP z) (centralW z r)

theorem selected_boundary_slopes (z : Exponents) :
    selectedSlopeU z 1 = -physicalMassA z ∧ selectedSlopeV z 1 = -physicalMassB z := by
  have hu := (selected_equations z).1.flux (by norm_num : (0:ℝ)≤1)
  have hv := (selected_equations z).2.flux (by norm_num : (0:ℝ)≤1)
  rw [one_mul,PlanarPDE.DiskAllPath.radial_negative_source_mass
    (fun r hr => (PlanarPDE.DiskAllPath.selected_sources_closed z hr).1) (by norm_num) le_rfl] at hu
  rw [one_mul,PlanarPDE.DiskAllPath.radial_negative_source_mass
    (fun r hr => (PlanarPDE.DiskAllPath.selected_sources_closed z hr).2) (by norm_num) le_rfl] at hv
  exact ⟨hu,hv⟩

/-- Both true half-line central masses equal the actual physical disk
source integrals with precisely the paper's normalization factors. -/
theorem actual_central_fluxes (z : Exponents) :
    centralA z = exponentQ z*physicalMassA z/centerM z ∧
    centralTau z*centralJ z = exponentP z*physicalMassB z/centerN z := by
  let a := actualNormalizedSolution z
  let R := 1/centralScale z
  have hR : 0 < R := one_div_pos.mpr (centralScale_pos z)
  have hε : centralScale z ≠ 0 := (centralScale_pos z).ne'
  have hU : ContinuousOn (fun r => powerSource (exponentP z) (centralW z r)) (Ici 0) :=
    (powerSource_continuous (zero_lt_one.trans z.2.1)).comp_continuousOn a.equation_w.continuous
  have hW : ContinuousOn (fun r => centralTau z*powerSource (exponentQ z) (centralZ z r)) (Ici 0) :=
    continuousOn_const.mul ((powerSource_continuous (zero_lt_one.trans z.2.2)).comp_continuousOn a.equation_z.continuous)
  have htu := a.equation_z.exact_tail_of_compact_source hU hR (fun r hr => by
    change powerSource (exponentP z) (centralW z r) = 0
    exact (actual_sources_zero_tail z r hr).1)
  have htw := a.equation_w.exact_tail_of_compact_source hW hR (fun r hr => by
    change centralTau z*powerSource (exponentQ z) (centralZ z r) = 0
    rw [(actual_sources_zero_tail z r hr).2,mul_zero])
  have hu := (htu.2.2 R le_rfl).2
  have hv := (htw.2.2 R le_rfl).2
  change R*((exponentQ z/centerM z)*centralScale z*selectedSlopeU z (centralScale z*R)) = -centralA z at hu
  change R*((exponentP z/centerN z)*centralScale z*selectedSlopeV z (centralScale z*R)) =
    -(∫r in Ioi 0,r*(centralTau z*powerSource (exponentQ z) (centralZ z r))) at hv
  have hj : (∫r in Ioi 0,r*(centralTau z*powerSource (exponentQ z) (centralZ z r))) = centralTau z*centralJ z := by
    simp only [show (fun r => r*(centralTau z*powerSource (exponentQ z) (centralZ z r))) =
      (fun r => centralTau z*(r*powerSource (exponentQ z) (centralZ z r))) by funext r; ring,
      integral_const_mul,centralJ]
  rw [hj] at hv
  dsimp only [R] at hu hv
  rw [mul_one_div_cancel hε,(selected_boundary_slopes z).1] at hu
  rw [mul_one_div_cancel hε,(selected_boundary_slopes z).2] at hv
  have heu : (1/centralScale z)*((exponentQ z/centerM z)*centralScale z*(-physicalMassA z)) =
      -(exponentQ z*physicalMassA z/centerM z) := by field_simp
  have hev : (1/centralScale z)*((exponentP z/centerN z)*centralScale z*(-physicalMassB z)) =
      -(exponentP z*physicalMassB z/centerN z) := by field_simp
  rw [heu] at hu
  rw [hev] at hv
  exact ⟨neg_injective hu.symm,neg_injective hv.symm⟩

end DiskEndpointInner
