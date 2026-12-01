import PaperIdentificationPhysicalMoments

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore

theorem singular_moment_coefficient_error {M J a c s L E:ℝ}
    (hM:|M-2*Real.pi*a|≤E) (hJ:|J-2*Real.pi*(c-s)|≤E) :
    |L/(2*Real.pi)*M-(1/(2*Real.pi))*J-(a*L-c+s)|≤
      ((1+|L|)/(2*Real.pi))*E := by
  have hpi:0<2*Real.pi:=by positivity
  have he:L/(2*Real.pi)*M-(1/(2*Real.pi))*J-(a*L-c+s)=
      (L*(M-2*Real.pi*a)-(J-2*Real.pi*(c-s)))/(2*Real.pi):=by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hpi]
  apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (by simpa only [abs_mul] using mul_le_mul_of_nonneg_left hM (abs_nonneg L)) hJ)) hpi.le).trans_eq
  ring

end PlanarArxiv.Multicore
