import NonlinearPhysicalWeighted
import LinearActualContinuousEstimate
import LinearFiniteClosedMaps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The manuscript supremum over the open domain equals the norm of its
continuous closed-domain representative, including the empty-domain case. -/
theorem closedDatum_starGauge_one {Ω:Set E} (hb:Bornology.IsBounded Ω)
    (f:closure Ω →ᵇ ℝ) :
    starGauge Ω (fun _=>1) (closedDatumExtension f)=‖f‖ := by
  have hd:=continuous_datum_starGauge hb (closedDatumExtension f).continuous.continuousOn
    (w:=fun _=>1) (fun _ _=>le_rfl)
  apply le_antisymm
  · apply (starGauge_bound (norm_nonneg f) ?_).2
    intro x hx
    simpa only [div_one,closedDatumExtension_apply f x (subset_closure hx),Real.norm_eq_abs]
      using f.norm_coe_le_norm ⟨x,subset_closure hx⟩
  · apply (BoundedContinuousFunction.norm_le hd.2.1).mpr
    intro x
    have hh:closure Ω⊆{y:E | |closedDatumExtension f y| ≤ starGauge Ω (fun _=>1) (closedDatumExtension f)} :=
      closure_minimal (by intro y hy; simpa only [Set.mem_ofPred_eq,mul_one] using hd.2.2 y hy)
        (isClosed_le (closedDatumExtension f).continuous.abs continuous_const)
    simpa only [Set.mem_ofPred_eq,closedDatumExtension_apply f x x.property,Real.norm_eq_abs] using hh x.property

theorem continuous_physicalNonlinearRemainder {p:ℝ} (hp:1 < p)
    {b h:E→ℝ} (hb:Continuous b) (hh:Continuous h) :
    Continuous (fun x=>physicalNonlinearRemainder p (b x) (h x)) := by
  unfold physicalNonlinearRemainder
  exact (((hb.add hh).max continuous_const).rpow_const (by intro x; exact Or.inr (by linarith))).sub
    ((hb.max continuous_const).rpow_const (by intro x; exact Or.inr (by linarith))) |>.sub
      ((continuous_const.mul ((hb.max continuous_const).rpow_const
        (by intro x; exact Or.inr (by linarith)))).mul hh)

/-- The actual nonlinear source on the complete closed-domain function space. -/
def closedNonlinearRemainder {Ω:Set E} (hb:Bornology.IsBounded Ω)
    (p:ℝ) (hp:1 < p) (b h:closure Ω →ᵇ ℝ) : closure Ω →ᵇ ℝ :=
  closedContinuousDatum hb
    (fun x=>physicalNonlinearRemainder p (closedDatumExtension b x) (closedDatumExtension h x))
    (continuous_physicalNonlinearRemainder hp (closedDatumExtension b).continuous
      (closedDatumExtension h).continuous).continuousOn

theorem closedNonlinearRemainder_apply {Ω:Set E} (hb:Bornology.IsBounded Ω)
    (p:ℝ) (hp:1 < p) (b h:closure Ω →ᵇ ℝ) (x:closure Ω) :
    closedNonlinearRemainder hb p hp b h x=physicalNonlinearRemainder p (b x) (h x) := by
  simp only [closedNonlinearRemainder,closedContinuousDatum_apply,
    closedDatumExtension_apply _ x x.property]

def closedWeightedSize {Ω:Set E} (w:E→ℝ) (f:closure Ω →ᵇ ℝ) : ℝ :=
  starGauge Ω w (closedDatumExtension f)

theorem closedWeightedSize_remainder {Ω:Set E} (hb:Bornology.IsBounded Ω)
    (w:E→ℝ) (p:ℝ) (hp:1 < p) (b h:closure Ω →ᵇ ℝ) :
    closedWeightedSize w (closedNonlinearRemainder hb p hp b h)=
      starGauge Ω w (fun x=>physicalNonlinearRemainder p
        (closedDatumExtension b x) (closedDatumExtension h x)) := by
  apply starGauge_eq_of_eqOn
  intro x hx
  simp only [closedDatumExtension_apply _ x (subset_closure hx),closedNonlinearRemainder_apply]

theorem closedWeightedSize_remainder_sub {Ω:Set E} (hb:Bornology.IsBounded Ω)
    (w:E→ℝ) (p:ℝ) (hp:1 < p) (b h k:closure Ω →ᵇ ℝ) :
    closedWeightedSize w (closedNonlinearRemainder hb p hp b h-closedNonlinearRemainder hb p hp b k)=
      starGauge Ω w (fun x=>physicalNonlinearRemainder p
        (closedDatumExtension b x) (closedDatumExtension h x)-physicalNonlinearRemainder p
        (closedDatumExtension b x) (closedDatumExtension k x)) := by
  apply starGauge_eq_of_eqOn
  intro x hx
  simp only [closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.sub_apply,
    closedNonlinearRemainder_apply]

theorem closedDatum_starGauge_sub {Ω:Set E} (hb:Bornology.IsBounded Ω)
    (f g:closure Ω →ᵇ ℝ) :
    starGauge Ω (fun _=>1) (fun x=>closedDatumExtension f x-closedDatumExtension g x)=‖f-g‖ := by
  rw [←closedDatum_starGauge_one hb (f-g)]
  apply starGauge_eq_of_eqOn
  intro x hx
  simp only [closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.sub_apply]

end RadialPower.NonlinearFixedPoint
