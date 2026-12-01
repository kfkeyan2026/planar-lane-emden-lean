import ProjectionPhysicalCell

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionCell

def amplitudeU (p q L : ℝ) : ℝ :=
  Real.exp ((2*(p+1)*L-p*Real.log p-Real.log q)/(p*q-1))
def amplitudeV (p q L : ℝ) : ℝ :=
  Real.exp ((2*(q+1)*L-q*Real.log q-Real.log p)/(p*q-1))

theorem log_prefactor {δ q B A p : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (hB : 0 < B) (hA : 0 < A) :
    Real.log (δ^2*q*B^p/A)=2*Real.log δ+Real.log q+p*Real.log B-Real.log A := by
  rw [Real.log_div (by positivity) hA.ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hB p).ne',
    Real.log_mul (pow_ne_zero 2 hδ.ne') hq.ne',Real.log_pow,Real.log_rpow hB]
  norm_num

theorem actual_amplitude_balances {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (L : ℝ) :
    0 < amplitudeU p q L ∧ 0 < amplitudeV p q L ∧
    (Real.exp (-L))^2*q*(amplitudeV p q L)^p/(amplitudeU p q L)=1 ∧
    (Real.exp (-L))^2*p*(amplitudeU p q L)^q/(amplitudeV p q L)=1 := by
  have hA : 0 < amplitudeU p q L := Real.exp_pos _
  have hB : 0 < amplitudeV p q L := Real.exp_pos _
  have hd : 0 < p*q-1 := by nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)]
  refine ⟨hA,hB,?_,?_⟩
  · apply Real.log_injOn_pos (by change (0 : ℝ) < _; positivity) (show (0 : ℝ) < 1 by norm_num)
    rw [log_prefactor (Real.exp_pos _) (zero_lt_one.trans hq) hB hA,Real.log_one]
    simp only [amplitudeU,amplitudeV,Real.log_exp]
    field_simp [hd.ne',show q*p-1 ≠ 0 by nlinarith]
    ring
  · apply Real.log_injOn_pos (by change (0 : ℝ) < _; positivity) (show (0 : ℝ) < 1 by norm_num)
    rw [log_prefactor (Real.exp_pos _) (zero_lt_one.trans hp) hA hB,Real.log_one]
    simp only [amplitudeU,amplitudeV,Real.log_exp]
    field_simp [hd.ne',show q*p-1 ≠ 0 by nlinarith]
    ring

/-- The actual positive amplitudes are uniquely determined by the two
original balance equations, not selected independently. -/
theorem actual_amplitude_uniqueness {p q A B L : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hA : 0 < A) (hB : 0 < B)
    (hU : (Real.exp (-L))^2*q*B^p/A=1)
    (hV : (Real.exp (-L))^2*p*A^q/B=1) :
    A=amplitudeU p q L ∧ B=amplitudeV p q L := by
  have hd : 0 < p*q-1 := by nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)]
  have h₁ := congrArg Real.log hU
  have h₂ := congrArg Real.log hV
  rw [log_prefactor (Real.exp_pos _) (zero_lt_one.trans hq) hB hA,Real.log_exp,Real.log_one] at h₁
  rw [log_prefactor (Real.exp_pos _) (zero_lt_one.trans hp) hA hB,Real.log_exp,Real.log_one] at h₂
  have hlogA : Real.log A=(2*(p+1)*L-p*Real.log p-Real.log q)/(p*q-1) := by
    apply (eq_div_iff hd.ne').mpr
    linear_combination h₁+p*h₂
  have hlogB : Real.log B=(2*(q+1)*L-q*Real.log q-Real.log p)/(p*q-1) := by
    apply (eq_div_iff hd.ne').mpr
    linear_combination q*h₁+h₂
  exact ⟨(Real.exp_log hA).symm.trans (congrArg Real.exp hlogA),
    (Real.exp_log hB).symm.trans (congrArg Real.exp hlogB)⟩

/-- The explicitly defined amplitudes and scale produce the genuine
classical positive-part PDEs throughout the plane, including the centre. -/
theorem actual_defined_physical_cells {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 1 < p) (hq : 1 < q) (L : ℝ) (ξ : Plane) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    let U := fun x : Plane => (A/q)*(q+a.u (δ⁻¹*‖x-ξ‖))
    let V := fun x : Plane => (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))
    ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧ ∀ x : Plane,
      -Laplacian.laplacian U x=(max (V x) 0)^p ∧
      -Laplacian.laplacian V x=(max (U x) 0)^q := by
  obtain ⟨hA,hB,hU,hV⟩ := actual_amplitude_balances hp hq L
  exact actual_physical_cell_equations a hp hq hA hB (Real.exp_pos _) ξ hU hV

end RadialPower.ProjectionCell

#print axioms RadialPower.ProjectionCell.log_prefactor
#print axioms RadialPower.ProjectionCell.actual_amplitude_balances
#print axioms RadialPower.ProjectionCell.actual_amplitude_uniqueness
#print axioms RadialPower.ProjectionCell.actual_defined_physical_cells
