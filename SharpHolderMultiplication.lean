import DifferentialGeometry.Analysis.Schauder.Holder.CompleteSpace
import Mathlib.Tactic

noncomputable section

open scoped NNReal

namespace DifferentialGeometry.Analysis.Schauder

variable {X : Type*} [MetricSpace X] {alpha : NNReal}

private theorem boundedHolder_product_holderWith
    (a f : BoundedHolderSpace (X := X) (F := ℝ) alpha) :
    HolderWith (2 * ‖a‖₊ * ‖f‖₊) alpha (fun x => a x * f x) := by
  intro x y
  have ha := (boundedHolderSpace_holderWith a).dist_le x y
  have hf := (boundedHolderSpace_holderWith f).dist_le x y
  rw [dist_eq_norm] at ha hf
  have hax := norm_boundedHolderSpace_apply_le a x
  have hfy := norm_boundedHolderSpace_apply_le f y
  have hpow : 0 ≤ dist x y ^ (alpha : ℝ) :=
    Real.rpow_nonneg (dist_nonneg) _
  have hfirst :
      ‖a x‖ * ‖f x - f y‖ ≤
        ‖a‖ * (‖f‖ * dist x y ^ (alpha : ℝ)) :=
    mul_le_mul hax hf (norm_nonneg _) (norm_nonneg _)
  have hsecond :
      ‖a x - a y‖ * ‖f y‖ ≤
        (‖a‖ * dist x y ^ (alpha : ℝ)) * ‖f‖ :=
    mul_le_mul ha hfy (norm_nonneg _) (mul_nonneg (norm_nonneg _) hpow)
  have hreal :
      dist (a x * f x) (a y * f y) ≤
        (2 * ‖a‖ * ‖f‖) * dist x y ^ (alpha : ℝ) := by
    rw [dist_eq_norm]
    calc
      ‖a x * f x - a y * f y‖ =
          ‖a x * (f x - f y) + (a x - a y) * f y‖ := by
            congr 1
            ring
      _ ≤ ‖a x * (f x - f y)‖ + ‖(a x - a y) * f y‖ :=
        norm_add_le _ _
      _ = ‖a x‖ * ‖f x - f y‖ + ‖a x - a y‖ * ‖f y‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ ‖a‖ * (‖f‖ * dist x y ^ (alpha : ℝ)) +
          (‖a‖ * dist x y ^ (alpha : ℝ)) * ‖f‖ :=
        add_le_add hfirst hsecond
      _ = (2 * ‖a‖ * ‖f‖) * dist x y ^ (alpha : ℝ) := by ring
  rw [edist_dist, edist_dist]
  calc
    ENNReal.ofReal (dist (a x * f x) (a y * f y)) ≤
        ENNReal.ofReal ((2 * ‖a‖ * ‖f‖) *
          dist x y ^ (alpha : ℝ)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = (↑(2 * ‖a‖₊ * ‖f‖₊) : ENNReal) *
        ENNReal.ofReal (dist x y) ^ (alpha : ℝ) := by
      rw [ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg a))
          (norm_nonneg f)),
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg alpha.coe_nonneg]
      congr 1
      change ENNReal.ofReal
          ((↑(2 * ‖a‖₊ * ‖f‖₊) : ℝ)) =
        (↑(2 * ‖a‖₊ * ‖f‖₊) : ENNReal)
      simp [enorm_eq_nnnorm]

private theorem boundedHolder_product_gauge_le
    (a f : BoundedHolderSpace (X := X) (F := ℝ) alpha) :
    eHolderGauge alpha (fun x => a x * f x) ≤
      ENNReal.ofReal (3 * ‖a‖ * ‖f‖) := by
  have hsup :
      eSupNormOn Set.univ (fun x => a x * f x) ≤
        ENNReal.ofReal (‖a‖ * ‖f‖) := by
    unfold eSupNormOn
    apply iSup_le
    intro x
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul]
    exact mul_le_mul
      (norm_boundedHolderSpace_apply_le a x)
      (norm_boundedHolderSpace_apply_le f x)
      (norm_nonneg _) (norm_nonneg _)
  have hholder :
      eHolderNorm alpha (fun x => a x * f x) ≤
        ENNReal.ofReal (2 * ‖a‖ * ‖f‖) := by
    have h := (boundedHolder_product_holderWith a f).eHolderNorm_le
    have hc :
        (↑(2 * ‖a‖₊ * ‖f‖₊) : ENNReal) =
          ENNReal.ofReal (2 * ‖a‖ * ‖f‖) := by
      change (↑(2 * ‖a‖₊ * ‖f‖₊) : ENNReal) =
        ENNReal.ofReal ((↑(2 * ‖a‖₊ * ‖f‖₊) : ℝ))
      simp [enorm_eq_nnnorm]
    exact h.trans_eq hc
  unfold eHolderGauge
  calc
    _ ≤ ENNReal.ofReal (‖a‖ * ‖f‖) +
        ENNReal.ofReal (2 * ‖a‖ * ‖f‖) :=
      add_le_add hsup hholder
    _ = ENNReal.ofReal
        (‖a‖ * ‖f‖ + 2 * ‖a‖ * ‖f‖) := by
      rw [ENNReal.ofReal_add
        (mul_nonneg (norm_nonneg a) (norm_nonneg f))
        (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg a))
          (norm_nonneg f))]
    _ = ENNReal.ofReal (3 * ‖a‖ * ‖f‖) := by
      congr 1
      ring

theorem boundedHolder_product_isBoundedHolder
    (a f : BoundedHolderSpace (X := X) (F := ℝ) alpha) :
    IsBoundedHolder alpha (fun x => a x * f x) := by
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (boundedHolder_product_gauge_le a f)

def boundedHolderProduct
    (a f : BoundedHolderSpace (X := X) (F := ℝ) alpha) :
    BoundedHolderSpace (X := X) (F := ℝ) alpha :=
  ⟨fun x => a x * f x, boundedHolder_product_isBoundedHolder a f⟩

theorem boundedHolderProduct_norm_le
    (a f : BoundedHolderSpace (X := X) (F := ℝ) alpha) :
    ‖boundedHolderProduct a f‖ ≤ 3 * ‖a‖ * ‖f‖ := by
  have hfinite :
      eHolderGauge alpha (fun x => a x * f x) ≠ ⊤ :=
    boundedHolder_product_isBoundedHolder a f
  have hle := ENNReal.toReal_mono
    (show ENNReal.ofReal (3 * ‖a‖ * ‖f‖) ≠ ⊤ from
      ENNReal.ofReal_ne_top)
    (boundedHolder_product_gauge_le a f)
  rw [ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg a))
      (norm_nonneg f))] at hle
  exact hle

def boundedHolderMultiplication
    (a : BoundedHolderSpace (X := X) (F := ℝ) alpha) :
    BoundedHolderSpace (X := X) (F := ℝ) alpha →L[ℝ]
      BoundedHolderSpace (X := X) (F := ℝ) alpha :=
  (show BoundedHolderSpace (X := X) (F := ℝ) alpha →ₗ[ℝ]
      BoundedHolderSpace (X := X) (F := ℝ) alpha from
    { toFun := boundedHolderProduct a
      map_add' := by
        intro f g
        apply boundedHolderSpace_ext
        intro x
        change a x * (f x + g x) = a x * f x + a x * g x
        ring
      map_smul' := by
        intro c f
        apply boundedHolderSpace_ext
        intro x
        change a x * (c * f x) = c * (a x * f x)
        ring }).mkContinuous (3 * ‖a‖) (by
          intro f
          exact boundedHolderProduct_norm_le a f)

@[simp]
theorem boundedHolderMultiplication_apply
    (a f : BoundedHolderSpace (X := X) (F := ℝ) alpha) (x : X) :
    boundedHolderMultiplication a f x = a x * f x :=
  rfl

theorem boundedHolderMultiplication_norm_le
    (a : BoundedHolderSpace (X := X) (F := ℝ) alpha) :
    ‖boundedHolderMultiplication a‖ ≤ 3 * ‖a‖ := by
  apply (boundedHolderMultiplication a).opNorm_le_bound
    (mul_nonneg (by norm_num) (norm_nonneg a))
  intro f
  exact boundedHolderProduct_norm_le a f

end DifferentialGeometry.Analysis.Schauder
