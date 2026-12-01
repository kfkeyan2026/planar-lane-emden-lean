import DiskEndpointInnerActualNormalization
import RadialCompactSourceTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

theorem PowerSolution.antitone {p q τ : ℝ} (a : PowerSolution p q τ) (hτ : 0 ≤ τ) :
    AntitoneOn a.z (Ici 0) ∧ AntitoneOn a.w (Ici 0) := by
  have hz := a.equation_z.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using powerSource_nonneg p (a.w r))
  have hw := a.equation_w.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using mul_nonneg hτ (powerSource_nonneg q (a.z r)))
  constructor
  · intro x hx y hy hxy
    have hh := hz hx hy hxy
    change -a.z x ≤ -a.z y at hh
    linarith
  · intro x hx y hy hxy
    have hh := hw hx hy hxy
    change -a.w x ≤ -a.w y at hh
    linarith

theorem central_boundary_values (z : Exponents) :
    centralZ z (1/centralScale z) = -exponentQ z ∧
    centralW z (1/centralScale z) = -exponentP z := by
  have hε := centralScale_pos z
  have hu : selectedProfileU z 1=0 := by
    simp only [selectedProfileU,mul_one,(selected_radius_spec z).2.1,mul_zero]
  have hv : selectedProfileV z 1=0 := by
    simp only [selectedProfileV,mul_one,(selected_radius_spec z).2.2.1,mul_zero]
  simp only [centralZ,centralW,mul_one_div_cancel hε.ne',hu,hv,mul_zero,add_zero,and_self]

theorem actual_sources_zero_tail (z : Exponents) : ∀r≥1/centralScale z,
    powerSource (exponentP z) (centralW z r) = 0 ∧
    powerSource (exponentQ z) (centralZ z r) = 0 := by
  have hε := centralScale_pos z
  have hR : 0 < 1/centralScale z := one_div_pos.mpr hε
  have ha := (actualNormalizedSolution z).antitone (centralTau_pos z).le
  intro r hr
  have hu := ha.1 hR.le (hR.le.trans hr) hr
  have hv := ha.2 hR.le (hR.le.trans hr) hr
  change centralZ z r ≤ centralZ z (1/centralScale z) at hu
  change centralW z r ≤ centralW z (1/centralScale z) at hv
  rw [(central_boundary_values z).1] at hu
  rw [(central_boundary_values z).2] at hv
  exact ⟨powerSource_zero (zero_lt_one.trans z.2.1) hv,
    powerSource_zero (zero_lt_one.trans z.2.2) hu⟩

def centralJ (z : Exponents) : ℝ :=
  ∫r in Ioi 0,r*powerSource (exponentQ z) (centralZ z r)
def centralK (z : Exponents) : ℝ :=
  ∫r in Ioi 0,r*Real.log r*powerSource (exponentQ z) (centralZ z r)

theorem actual_central_source_integrable (z : Exponents) :
    IntegrableOn (fun r => r*powerSource (exponentQ z) (centralZ z r)) (Ioi 0) ∧
    IntegrableOn (fun r => r*Real.log r*powerSource (exponentQ z) (centralZ z r)) (Ioi 0) := by
  have hc : ContinuousOn (fun r => powerSource (exponentQ z) (centralZ z r)) (Ici 0) :=
    (powerSource_continuous (zero_lt_one.trans z.2.2)).comp_continuousOn
      (actualNormalizedSolution z).equation_z.continuous
  have hR : 0 ≤ 1/centralScale z := (one_div_pos.mpr (centralScale_pos z)).le
  exact ⟨integrable_halfline_of_zero_tail (continuousOn_id.mul hc) hR
      (fun r hr => by rw [(actual_sources_zero_tail z r hr).2,mul_zero]),
    integrable_halfline_of_zero_tail (Real.continuous_mul_log.continuousOn.mul hc) hR
      (fun r hr => by rw [(actual_sources_zero_tail z r hr).2,mul_zero])⟩

/-- The exact original logarithmic moment identity follows from the
same finite profile at its actual simultaneous physical boundary. -/
theorem actual_central_log_identity (z : Exponents) :
    exponentP z = centralTau z*centralJ z*Real.log (1/centralScale z)-centralTau z*centralK z := by
  let a := actualNormalizedSolution z
  have hc : ContinuousOn (fun r => centralTau z*powerSource (exponentQ z) (centralZ z r)) (Ici 0) :=
    continuousOn_const.mul ((powerSource_continuous (zero_lt_one.trans z.2.2)).comp_continuousOn a.equation_z.continuous)
  have ht := a.equation_w.exact_tail_of_compact_source hc
    (one_div_pos.mpr (centralScale_pos z))
    (fun r hr => by
      change centralTau z*powerSource (exponentQ z) (centralZ z r) = 0
      rw [(actual_sources_zero_tail z r hr).2,mul_zero])
  have hh := (ht.2.2 (1/centralScale z) le_rfl).1
  rw [a.initial_w,zero_add] at hh
  change centralW z (1/centralScale z) = _ at hh
  rw [(central_boundary_values z).2] at hh
  have hj : (∫r in Ioi 0,r*(centralTau z*powerSource (exponentQ z) (centralZ z r))) = centralTau z*centralJ z := by
    simp only [show (fun r => r*(centralTau z*powerSource (exponentQ z) (centralZ z r))) =
      (fun r => centralTau z*(r*powerSource (exponentQ z) (centralZ z r))) by funext r; ring,
      integral_const_mul,centralJ]
  have hk : (∫r in Ioi 0,r*Real.log r*(centralTau z*powerSource (exponentQ z) (centralZ z r))) = centralTau z*centralK z := by
    simp only [show (fun r => r*Real.log r*(centralTau z*powerSource (exponentQ z) (centralZ z r))) =
      (fun r => centralTau z*(r*Real.log r*powerSource (exponentQ z) (centralZ z r))) by funext r; ring,
      integral_const_mul,centralK]
  change -exponentP z = -(∫r in Ioi 0,r*(centralTau z*powerSource (exponentQ z) (centralZ z r)))*
    Real.log (1/centralScale z)+(∫r in Ioi 0,r*Real.log r*(centralTau z*powerSource (exponentQ z) (centralZ z r))) at hh
  rw [hj,hk] at hh
  linarith

end DiskEndpointInner
