import DiskEndpointInnerPowerIVP
import DiskAllPositiveOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

/-- The exact global positive-part identities of the canonical extension. -/
theorem selected_sources_global (z : Exponents) (r : ℝ) :
    selectedSourceU z r = -positivePower (exponentP z) (selectedProfileV z r) ∧
    selectedSourceV z r = -positivePower (exponentQ z) (selectedProfileU z r) := by
  have hR := (selected_radius_spec z).1
  have hA : 0 < selectedAmplitudeU z := Real.rpow_pos_of_pos hR _
  have hB : 0 < selectedAmplitudeV z := Real.rpow_pos_of_pos hR _
  have hb := scaling_power_balances (p:=exponentP z) (q:=exponentQ z) z.2.1 z.2.2 hR
  constructor
  · dsimp [selectedSourceU,selectedProfileV]
    rw [positivePower_mul hB.le]
    change selectedRadius z^(scalingAlpha (exponentP z) (exponentQ z))*(selectedRadius z)^2 *
      -positivePower (exponentP z) ((shooting z (selectedParameter z)).v (selectedRadius z*r)) = _
    rw [hb.1]
    dsimp only [selectedAmplitudeV]
    ring
  · dsimp [selectedSourceV,selectedProfileU]
    rw [positivePower_mul hA.le]
    change selectedRadius z^(scalingBeta (exponentP z) (exponentQ z))*(selectedRadius z)^2 *
      -positivePower (exponentQ z) ((shooting z (selectedParameter z)).u (selectedRadius z*r)) = _
    rw [hb.2]
    dsimp only [selectedAmplitudeU]
    ring

theorem powerSource_normalized {p N : ℝ} (hp : 0 < p) (hN : 0 < N) (v : ℝ) :
    powerSource p (-p+(p/N)*v) = positivePower p v/N^p := by
  have he : 1+(-p+(p/N)*v)/p = (1/N)*v := by field_simp; ring
  change positivePower p (1+(-p+(p/N)*v)/p) = _
  rw [he,positivePower_mul (by positivity : (0:ℝ) ≤ 1/N),Real.div_rpow zero_le_one hN.le,
    Real.one_rpow]
  ring

def centerM (z : Exponents) : ℝ := selectedProfileU z 0
def centerN (z : Exponents) : ℝ := selectedProfileV z 0
def centralScale (z : Exponents) : ℝ :=
  Real.sqrt (centerM z/(exponentQ z*(centerN z)^(exponentP z)))
def centralTau (z : Exponents) : ℝ :=
  (exponentP z/centerN z)*(centralScale z)^2*(centerM z)^(exponentQ z)

theorem centers_pos (z : Exponents) : 0 < centerM z ∧ 0 < centerN z := by
  have hh := (selected_disk_properties z).2.1 0 (by simp)
  have hh' : 0 < selectedPlaneU z 0 ∧ 0 < selectedPlaneV z 0 := ⟨hh.1,hh.2.1⟩
  simpa only [selectedPlaneU,selectedPlaneV,norm_zero,centerM,centerN] using hh'

theorem centralScale_pos (z : Exponents) : 0 < centralScale z := by
  apply Real.sqrt_pos.mpr
  exact div_pos (centers_pos z).1 (mul_pos (zero_lt_one.trans z.2.2)
    (Real.rpow_pos_of_pos (centers_pos z).2 _))

theorem centralScale_sq (z : Exponents) :
    (centralScale z)^2 = centerM z/(exponentQ z*(centerN z)^(exponentP z)) := by
  apply Real.sq_sqrt
  exact (div_pos (centers_pos z).1 (mul_pos (zero_lt_one.trans z.2.2)
    (Real.rpow_pos_of_pos (centers_pos z).2 _))).le

theorem centralTau_pos (z : Exponents) : 0 < centralTau z := by
  exact mul_pos (mul_pos (div_pos (zero_lt_one.trans z.2.1) (centers_pos z).2)
    (sq_pos_of_pos (centralScale_pos z))) (Real.rpow_pos_of_pos (centers_pos z).1 _)

theorem centralTau_original_formula (z : Exponents) :
    centralTau z = exponentP z*(centerM z)^(exponentQ z+1)/
      (exponentQ z*(centerN z)^(exponentP z+1)) := by
  rw [centralTau,centralScale_sq,Real.rpow_add (centers_pos z).1,
    Real.rpow_add (centers_pos z).2,Real.rpow_one,Real.rpow_one]
  ring

end DiskEndpointInner
