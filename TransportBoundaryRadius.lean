import TransportPhysicalCalculus

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.Transport
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The ordinary parameter derivative at a fixed spatial point retains
the motion of its distance from the centre. -/
theorem ordinary_boundary_radius_hasDerivAt
    (L : ℝ → ℝ) (ξ : ℝ → E) (L' : ℝ) (ξ' x : E)
    (hL : HasDerivAt L L' 0) (hξ : HasDerivAt ξ ξ' 0) (hx : x ≠ ξ 0) :
    HasDerivAt (fun t => Real.exp (L t)*‖x-ξ t‖)
      ((L'-⟪x-ξ 0,ξ'⟫_ℝ/‖x-ξ 0‖^2)*(Real.exp (L 0)*‖x-ξ 0‖)) 0 := by
  have hn : 0 < ‖x-ξ 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hv := (hasDerivAt_const (0:ℝ) x).sub hξ
  have hs := hv.norm_sq.sqrt (pow_ne_zero 2 hn.ne')
  have hnorm : HasDerivAt (fun t => ‖x-ξ t‖)
      (-⟪x-ξ 0,ξ'⟫_ℝ/‖x-ξ 0‖) 0 := by
    convert hs using 1
    · funext t
      simp only [Real.sqrt_sq (norm_nonneg _),Pi.sub_apply]
    · simp only [zero_sub,inner_neg_right,Real.sqrt_sq (norm_nonneg _),Pi.sub_apply]
      field_simp [hn.ne']
  have hh := hL.exp.mul hnorm
  apply hh.congr_deriv
  field_simp
  ring

theorem ordinary_boundary_gamma_bound (x ξ v : E) (L' d V : ℝ)
    (hd : 0 < d) (haway : d ≤ ‖x-ξ‖) (hV : ‖v‖ ≤ V) :
    |L'-⟪x-ξ,v⟫_ℝ/‖x-ξ‖^2| ≤ |L'|+V/d := by
  have hn : 0 < ‖x-ξ‖ := hd.trans_le haway
  have hV0 : 0 ≤ V := (norm_nonneg v).trans hV
  have hi : |⟪x-ξ,v⟫_ℝ| ≤ ‖x-ξ‖*‖v‖ := abs_real_inner_le_norm _ _
  have hb : |⟪x-ξ,v⟫_ℝ/‖x-ξ‖^2| ≤ V/d := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hn)]
    calc
      _ ≤ (‖x-ξ‖*‖v‖)/‖x-ξ‖^2 := div_le_div_of_nonneg_right hi (sq_nonneg _)
      _ = ‖v‖/‖x-ξ‖ := by field_simp
      _ ≤ V/‖x-ξ‖ := div_le_div_of_nonneg_right hV hn.le
      _ ≤ V/d := div_le_div_of_nonneg_left hV0 hd haway
  exact (abs_sub L' _).trans (add_le_add le_rfl hb)

end RadialPower.Transport
