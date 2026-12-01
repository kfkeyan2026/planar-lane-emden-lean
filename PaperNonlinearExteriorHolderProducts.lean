import PaperNonlinearExteriorTruncatedCorrection
import PaperNonlinearExteriorPowerHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal ENNReal BigOperators
namespace PlanarArxiv.Construction
open DifferentialGeometry.Analysis.Schauder
open RadialPower.ProjectionCell
local notation "E" => PlanarPDE.Plane

theorem boundedHolder_pair_bounds {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (U V : BoundedHolderSpace (X:=X) (F:=ℝ) α) {B : ℝ} (hB : ‖U‖+‖V‖ ≤ B) :
    (∀x,|U x|+|V x| ≤ B) ∧
    (∀x y,|U x-U y|+|V x-V y| ≤ B*dist x y^(α:ℝ)) := by
  constructor
  · intro x
    exact (add_le_add (by simpa only [Real.norm_eq_abs] using norm_boundedHolderSpace_apply_le U x)
      (by simpa only [Real.norm_eq_abs] using norm_boundedHolderSpace_apply_le V x)).trans hB
  · intro x y
    have hu := (boundedHolderSpace_holderWith U).dist_le x y
    have hv := (boundedHolderSpace_holderWith V).dist_le x y
    simp only [Real.dist_eq,coe_nnnorm] at hu hv
    have hh := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) (α:ℝ))
    nlinarith only [hu,hv,hh]

theorem exp_neg_le_concentration_power {p κ k₀ k₁ η : ℝ}
    (hp : 0 ≤ p) (hk₀ : 0 < k₀) (hκ : κ∈Icc k₀ k₁) (_hη : 0 ≤ η) (hη1 : η ≤ 1) :
    Real.exp (-p) ≤ (Real.exp (-(p*concentrationRate κ)))^η := by
  obtain ⟨hlo,hl,hu⟩ := concentrationRate_compact_bounds hk₀ hκ
  have hr : 0 ≤ concentrationRate κ := (hlo.trans_le hl).le
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul hη1 (show concentrationRate κ ≤ 1 by linarith) hr (by norm_num : (0:ℝ) ≤ 1)
  have hp' := mul_le_mul_of_nonneg_right hh hp
  nlinarith only [hp']

/-- Multiplication by the genuine finite cutoff preserves a quantitative
Holder bound on the entire closure, including its boundary. -/
theorem finite_cutoff_holder_product {N : ℕ} {α : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hα1 : α ≤ 1) :
    ∃C>0,∀ξ : Fin N→E,∀S : Set E,∀F : BoundedHolderSpace (X:=S) (F:=ℝ) α,
      (∀x : S,|finiteExteriorCutoff ξ r hr x*F x| ≤ C*‖F‖) ∧
      (∀x y : S,|finiteExteriorCutoff ξ r hr x*F x-finiteExteriorCutoff ξ r hr y*F y| ≤
        C*‖F‖*dist x y^(α:ℝ)) := by
  obtain ⟨B,hB,hj⟩ := finiteExteriorCutoff_global_jets N 4 hr
  refine ⟨4*B,by positivity,?_⟩
  intro ξ S F
  have hcoeff := cutoff_coefficients_of_four_jets (finiteExteriorCutoff_smooth ξ hr 4)
    (by linarith : 0 ≤ B) α.coe_nonneg (show (α:ℝ) ≤ 1 from hα1) (hj ξ)
  have hf (x : S) : |F x| ≤ ‖F‖ := by
    simpa only [Real.norm_eq_abs] using norm_boundedHolderSpace_apply_le F x
  constructor
  · intro x
    rw [abs_mul]
    have hh := mul_le_mul (hcoeff.1 x) (hf x) (abs_nonneg _) (by linarith : 0 ≤ B)
    nlinarith only [hh,mul_nonneg (by linarith : 0 ≤ B) (norm_nonneg F)]
  · intro x y
    have hh := (boundedHolderSpace_holderWith F).dist_le x y
    simp only [Real.dist_eq,coe_nnnorm] at hh
    have ht := scalar_pair_difference_bound (show 0 ≤ 2*B by positivity) (norm_nonneg F)
      (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) _) 
      ((hcoeff.1 x).trans (by linarith)) ((hcoeff.1 y).trans (by linarith)) (hf x) (hf y)
      (by simpa only [Subtype.dist_eq] using hcoeff.2.1 x y) hh
    convert ht using 1; ring

end PlanarArxiv.Construction
