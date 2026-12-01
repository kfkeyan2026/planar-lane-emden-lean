import PaperLogInversePotentialBound

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace PlanarArxiv.LogInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "B" => (E →ᵇ ℝ)

def logPairRange (u v:E→ℝ) : Set ℝ :=
  Set.range fun y=>(|u y|+|v y|)/ell y

def logPairNorm (u v:E→ℝ) : ℝ := sSup (logPairRange u v)

structure InLogPairSpace (u v:E→ℝ) : Prop where
  continuous_left : Continuous u
  continuous_right : Continuous v
  bounded : BddAbove (logPairRange u v)

theorem InLogPairSpace.point_bound {u v:E→ℝ} (h:InLogPairSpace u v) (y:E) :
    |u y|+|v y| ≤ logPairNorm u v * ell y := by
  apply (div_le_iff₀ (zero_lt_one.trans_le (one_le_ell y))).mp
  exact le_csSup h.bounded ⟨y,rfl⟩

theorem InLogPairSpace.norm_nonneg {u v:E→ℝ} (h:InLogPairSpace u v) :
    0 ≤ logPairNorm u v := by
  exact (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (zero_le_one.trans (one_le_ell 0))).trans
    (le_csSup h.bounded (show (|u 0|+|v 0|)/ell 0∈logPairRange u v from ⟨0,rfl⟩))

theorem InLogPairSpace.normalization {u v:E→ℝ} (h:InLogPairSpace u v) :
    ∃f:B×B,(∀z,ell z*f.1 z=u z) ∧ (∀z,ell z*f.2 z=v z) ∧ logPairNorm u v ≤ 2*‖f‖ := by
  have he (z:E):0 < ell z:=zero_lt_one.trans_le (one_le_ell z)
  have hub (z:E):‖u z/ell z‖ ≤ logPairNorm u v:=by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (he z),div_le_iff₀ (he z)]
    exact (le_add_of_nonneg_right (abs_nonneg (v z))).trans (h.point_bound z)
  have hvb (z:E):‖v z/ell z‖ ≤ logPairNorm u v:=by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (he z),div_le_iff₀ (he z)]
    exact (le_add_of_nonneg_left (abs_nonneg (u z))).trans (h.point_bound z)
  let a:B:=BoundedContinuousFunction.ofNormedAddCommGroup (fun z=>u z/ell z)
    (h.continuous_left.div continuous_ell (fun z=>(he z).ne')) _ hub
  let b:B:=BoundedContinuousFunction.ofNormedAddCommGroup (fun z=>v z/ell z)
    (h.continuous_right.div continuous_ell (fun z=>(he z).ne')) _ hvb
  have ha (z:E):ell z*a z=u z:=mul_div_cancel₀ _ (he z).ne'
  have hb (z:E):ell z*b z=v z:=mul_div_cancel₀ _ (he z).ne'
  refine ⟨(a,b),ha,hb,csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨z,rfl⟩
  change (|u z|+|v z|)/ell z ≤ 2*‖(a,b)‖
  rw [←ha z,←hb z,abs_mul,abs_mul,abs_of_pos (he z),←mul_add,mul_div_cancel_left₀ _ (he z).ne']
  have h1:|a z| ≤ ‖(a,b)‖:=(show |a z| ≤ ‖a‖ by simpa only [Real.norm_eq_abs] using a.norm_coe_le_norm z).trans (le_max_left _ _)
  have h2:|b z| ≤ ‖(a,b)‖:=(show |b z| ≤ ‖b‖ by simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm z).trans (le_max_right _ _)
  linarith

end PlanarArxiv.LogInverse
