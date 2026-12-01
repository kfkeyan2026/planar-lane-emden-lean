import ReversePohozaevActualNewtonGradient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology
namespace RadialPower.ReversePohozaev
open SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

def newtonInverseVector (x : E) : E := (‖x‖^2)⁻¹ • x

theorem newtonInverseVector_complex (x : E) :
    planeComplex (newtonInverseVector x)=star ((planeComplex x)⁻¹) := by
  simp only [newtonInverseVector,map_smul]
  rw [Complex.inv_def]
  change ((‖x‖^2)⁻¹ : ℝ) • planeComplex x =
    (starRingEnd ℂ) ((starRingEnd ℂ) (planeComplex x)*
      ((Complex.normSq (planeComplex x))⁻¹ : ℝ))
  rw [map_mul,Complex.conj_conj,Complex.conj_ofReal,Complex.normSq_eq_norm_sq,
    planeComplex.norm_map]
  change (↑((‖x‖^2)⁻¹) : ℂ) * planeComplex x = planeComplex x * ↑((‖x‖^2)⁻¹)
  exact mul_comm _ _

theorem newtonInverseVector_norm (x : E) : ‖newtonInverseVector x‖=‖x‖⁻¹ := by
  rw [←planeComplex.norm_map,newtonInverseVector_complex,norm_star,norm_inv,
    planeComplex.norm_map]

theorem newtonInverseVector_difference {x z : E} (hx : x ≠ 0) (hz : z ≠ 0) :
    ‖newtonInverseVector x-newtonInverseVector z‖=
      ‖x-z‖/(‖x‖*‖z‖) := by
  rw [←planeComplex.norm_map,map_sub,newtonInverseVector_complex,newtonInverseVector_complex,
    ←star_sub,norm_star,inv_sub_inv (by simpa using hx) (by simpa using hz),
    norm_div,norm_mul,←map_sub,planeComplex.norm_map,planeComplex.norm_map,planeComplex.norm_map,
    norm_sub_rev]

theorem scaled_inverse_inner_error {x y : E} (hx : 0 < ‖x‖)
    (hy : ‖y‖ ≤ ‖x‖/2) :
    ‖‖x‖ • (newtonInverseVector (x-y)-newtonInverseVector x)‖ ≤ 2*‖y‖/‖x‖ := by
  have hd : ‖x‖/2 ≤ ‖x-y‖ := by
    have h := norm_sub_norm_le x y
    linarith
  have hd0 : 0 < ‖x-y‖ := lt_of_lt_of_le (by linarith) hd
  rw [norm_smul,Real.norm_of_nonneg hx.le,
    newtonInverseVector_difference (norm_pos_iff.mp hd0) (norm_pos_iff.mp hx)]
  have he : (x-y)-x = -y := by abel
  rw [he,norm_neg]
  calc
    ‖x‖*(‖y‖/(‖x-y‖*‖x‖)) = ‖y‖/‖x-y‖ := by field_simp
    _ ≤ ‖y‖/(‖x‖/2) := div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hd
    _ = 2*‖y‖/‖x‖ := by ring

theorem scaled_inverse_far_error {x y : E} (hx : 0 < ‖x‖)
    (hy : ‖x‖/2 ≤ ‖x-y‖) :
    ‖‖x‖ • (newtonInverseVector (x-y)-newtonInverseVector x)‖ ≤ 3 := by
  have hn : ‖newtonInverseVector (x-y)-newtonInverseVector x‖ ≤
      ‖x-y‖⁻¹+‖x‖⁻¹ := by
    simpa only [newtonInverseVector_norm] using
      norm_sub_le (newtonInverseVector (x-y)) (newtonInverseVector x)
  rw [norm_smul,Real.norm_of_nonneg hx.le]
  have hmul : ‖x‖*‖x-y‖⁻¹ ≤ 2 := by
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (by linarith : 0 < ‖x-y‖)).mpr
    linarith
  calc
    _ ≤ ‖x‖*(‖x-y‖⁻¹+‖x‖⁻¹) := mul_le_mul_of_nonneg_left hn hx.le
    _ = ‖x‖*‖x-y‖⁻¹+1 := by rw [mul_add,mul_inv_cancel₀ hx.ne']
    _ ≤ 3 := by linarith

theorem scaled_inverse_global_error {x y : E} (hx : 0 < ‖x‖) :
    ‖‖x‖ • (newtonInverseVector (x-y)-newtonInverseVector x)‖ ≤
      ‖x‖*‖x-y‖⁻¹+1 := by
  rw [norm_smul,Real.norm_of_nonneg hx.le]
  calc
    _ ≤ ‖x‖*(‖newtonInverseVector (x-y)‖+‖newtonInverseVector x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hx.le
    _ = _ := by rw [newtonInverseVector_norm,newtonInverseVector_norm,mul_add,mul_inv_cancel₀ hx.ne']

end RadialPower.ReversePohozaev

