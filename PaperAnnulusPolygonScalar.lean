import PaperAnnulusPolygonDerivative
import PaperAnnulusDihedral

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric PlanarPDE
open scoped BigOperators Topology RealInnerProductSpace
namespace PlanarArxiv.AnnularGreen
local notation "E" => PlanarPDE.Plane

theorem continuous_polygon {k:ℕ} [NeZero k]:Continuous (@polygon k _):=
  continuous_pi fun _=>continuous_id.smul continuous_const

/-- The product supremum norm controls the error of the scalar radial force. -/
theorem polygon_scalar_error {k:ℕ} [NeZero k] (v G:Fin k→E) {g d ε:ℝ}
    (hv:∀i,v i=g • polygonDirection i)
    (hd:(∑i,inner ℝ (G i) (polygonDirection i))=(k:ℝ)*d)
    (herr:‖v-G‖≤ε):|g-d|≤ε:=by
  have hk:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hsum:(∑i,inner ℝ (v i-G i) (polygonDirection i))=(k:ℝ)*(g-d):=by
    simp_rw [inner_sub_left,hv,real_inner_smul_left,real_inner_self_eq_norm_sq,direction_norm]
    rw [Finset.sum_sub_distrib,hd]
    simp [mul_sub]
  have hbound:|(k:ℝ)*(g-d)|≤(k:ℝ)*ε:=calc
    _ = |∑i,inner ℝ (v i-G i) (polygonDirection i)|:=congrArg abs hsum.symm
    _ ≤ ∑i,|inner ℝ (v i-G i) (polygonDirection i)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_i:Fin k,ε:=by
      apply Finset.sum_le_sum
      intro i _
      have h:‖(v-G) i‖≤ε:=(norm_le_pi_norm _ i).trans herr
      exact (abs_real_inner_le_norm _ _).trans (by simpa [direction_norm] using h)
    _ = _:=by simp
  rw [abs_mul,abs_of_pos hk] at hbound
  exact (mul_le_mul_iff_right₀ hk).mp hbound

end PlanarArxiv.AnnularGreen
