import SharpHolderMultiplication
import Mathlib.Tactic

noncomputable section

open DifferentialGeometry.Analysis.Schauder Metric Set
open scoped NNReal

namespace RadialPower.SharpSchauder

def closedUpperPlane : Set ℂ := {z | 0 ≤ z.im}

def foldUpper (z : ℂ) : closedUpperPlane :=
  ⟨Complex.mk z.re |z.im|, by
    change 0 ≤ |z.im|
    exact abs_nonneg _⟩

@[simp]
theorem foldUpper_re (z : ℂ) :
    (foldUpper z : ℂ).re = z.re :=
  rfl

@[simp]
theorem foldUpper_im (z : ℂ) :
    (foldUpper z : ℂ).im = |z.im| :=
  rfl

theorem foldUpper_coe_of_im_nonneg (z : ℂ) (hz : 0 ≤ z.im) :
    (foldUpper z : ℂ) = z := by
  apply Complex.ext
  · rfl
  · exact abs_of_nonneg hz

@[simp]
theorem foldUpper_coe (z : closedUpperPlane) :
    (foldUpper (z : ℂ) : ℂ) = z :=
  foldUpper_coe_of_im_nonneg z z.property

@[simp]
theorem foldUpper_subtype (z : closedUpperPlane) :
    foldUpper (z : ℂ) = z := by
  apply Subtype.ext
  exact foldUpper_coe z

@[simp]
theorem foldUpper_norm (z : ℂ) :
    ‖(foldUpper z : ℂ)‖ = ‖z‖ := by
  have hsq :
      ‖(foldUpper z : ℂ)‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply,
      foldUpper_re, foldUpper_im]
    nlinarith [sq_abs z.im]
  nlinarith [norm_nonneg (foldUpper z : ℂ), norm_nonneg z]

theorem foldUpper_dist_le (z w : ℂ) :
    dist (foldUpper z) (foldUpper w) ≤ dist z w := by
  change dist (foldUpper z : ℂ) (foldUpper w : ℂ) ≤ dist z w
  rw [dist_eq_norm, dist_eq_norm]
  have habs : abs (abs z.im - abs w.im) ≤ abs (z.im - w.im) :=
    abs_abs_sub_abs_le_abs_sub _ _
  have him :
      (|z.im| - |w.im|) ^ 2 ≤ (z.im - w.im) ^ 2 := by
    nlinarith [sq_abs (|z.im| - |w.im|),
      sq_abs (z.im - w.im), abs_nonneg (|z.im| - |w.im|),
      abs_nonneg (z.im - w.im)]
  have hsq :
      ‖(foldUpper z : ℂ) - (foldUpper w : ℂ)‖ ^ 2 ≤
        ‖z - w‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, foldUpper_re, foldUpper_im]
    nlinarith
  nlinarith [norm_nonneg ((foldUpper z : ℂ) - (foldUpper w : ℂ)),
    norm_nonneg (z - w)]

theorem foldUpper_lipschitzWith : LipschitzWith 1 foldUpper := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa using foldUpper_dist_le z w

variable (alpha : NNReal)

theorem evenHolder_holderWith
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha) :
    HolderWith ‖f‖₊ alpha (fun z : ℂ => f (foldUpper z)) := by
  intro z w
  have hf := (boundedHolderSpace_holderWith f).dist_le
    (foldUpper z) (foldUpper w)
  have hp :
      dist (foldUpper z) (foldUpper w) ^ (alpha : ℝ) ≤
        dist z w ^ (alpha : ℝ) :=
    Real.rpow_le_rpow dist_nonneg (foldUpper_dist_le z w)
      alpha.coe_nonneg
  have hreal :
      dist (f (foldUpper z)) (f (foldUpper w)) ≤
        ‖f‖ * dist z w ^ (alpha : ℝ) :=
    hf.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg f))
  rw [edist_dist, edist_dist]
  calc
    ENNReal.ofReal (dist (f (foldUpper z)) (f (foldUpper w))) ≤
        ENNReal.ofReal (‖f‖ * dist z w ^ (alpha : ℝ)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = (‖f‖₊ : ENNReal) *
        ENNReal.ofReal (dist z w) ^ (alpha : ℝ) := by
      rw [ENNReal.ofReal_mul (norm_nonneg f),
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg alpha.coe_nonneg]
      simp [enorm_eq_nnnorm]

theorem evenHolder_gauge_le
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha) :
    eHolderGauge alpha (fun z : ℂ => f (foldUpper z)) ≤
      ENNReal.ofReal (2 * ‖f‖) := by
  have hsup :
      eSupNormOn Set.univ (fun z : ℂ => f (foldUpper z)) ≤
        ENNReal.ofReal ‖f‖ := by
    unfold eSupNormOn
    apply iSup_le
    intro z
    exact ENNReal.ofReal_le_ofReal
      (norm_boundedHolderSpace_apply_le f (foldUpper z))
  have hholder :
      eHolderNorm alpha (fun z : ℂ => f (foldUpper z)) ≤
        ENNReal.ofReal ‖f‖ := by
    simpa [enorm_eq_nnnorm] using
      (evenHolder_holderWith alpha f).eHolderNorm_le
  unfold eHolderGauge
  calc
    _ ≤ ENNReal.ofReal ‖f‖ + ENNReal.ofReal ‖f‖ :=
      add_le_add hsup hholder
    _ = ENNReal.ofReal (‖f‖ + ‖f‖) := by
      rw [ENNReal.ofReal_add (norm_nonneg f) (norm_nonneg f)]
    _ = ENNReal.ofReal (2 * ‖f‖) := by
      congr 1
      ring

theorem evenHolder_isBoundedHolder
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha) :
    IsBoundedHolder alpha (fun z : ℂ => f (foldUpper z)) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (evenHolder_gauge_le alpha f)

def evenHolderFunction
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha) :
    BoundedHolderSpace (X := ℂ) (F := ℝ) alpha :=
  ⟨fun z => f (foldUpper z), evenHolder_isBoundedHolder alpha f⟩

theorem evenHolderFunction_norm_le
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha) :
    ‖evenHolderFunction alpha f‖ ≤ 2 * ‖f‖ := by
  have h := ENNReal.toReal_mono
    (show ENNReal.ofReal (2 * ‖f‖) ≠ ⊤ from ENNReal.ofReal_ne_top)
    (evenHolder_gauge_le alpha f)
  rw [ENNReal.toReal_ofReal
    (mul_nonneg (by norm_num) (norm_nonneg f))] at h
  exact h

def evenHolderExtension :
    BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha →L[ℝ]
      BoundedHolderSpace (X := ℂ) (F := ℝ) alpha :=
  (show BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha →ₗ[ℝ]
      BoundedHolderSpace (X := ℂ) (F := ℝ) alpha from
    { toFun := evenHolderFunction alpha
      map_add' := by
        intro f g
        apply boundedHolderSpace_ext
        intro z
        rfl
      map_smul' := by
        intro c f
        apply boundedHolderSpace_ext
        intro z
        rfl }).mkContinuous 2 (by
          intro f
          exact evenHolderFunction_norm_le alpha f)

@[simp]
theorem evenHolderExtension_apply
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha)
    (z : ℂ) :
    evenHolderExtension alpha f z = f (foldUpper z) :=
  rfl

@[simp]
theorem evenHolderExtension_restrict
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha)
    (z : closedUpperPlane) :
    evenHolderExtension alpha f (z : ℂ) = f z := by
  simp

theorem evenHolderExtension_norm_le :
    ‖evenHolderExtension alpha‖ ≤ 2 := by
  apply (evenHolderExtension alpha).opNorm_le_bound (by norm_num)
  intro f
  exact evenHolderFunction_norm_le alpha f

theorem evenHolderExtension_apply_norm_le
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha) :
    ‖evenHolderExtension alpha f‖ ≤ 2 * ‖f‖ :=
  evenHolderFunction_norm_le alpha f

theorem evenHolderExtension_eq_zero_of_norm_gt
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha)
    (R : ℝ)
    (hf : ∀ x : closedUpperPlane, R < ‖(x : ℂ)‖ → f x = 0)
    (z : ℂ) (hz : R < ‖z‖) :
    evenHolderExtension alpha f z = 0 := by
  apply hf (foldUpper z)
  simpa using hz

theorem evenHolderExtension_support_subset_closedBall
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha)
    (R : ℝ)
    (hf : ∀ x : closedUpperPlane, R < ‖(x : ℂ)‖ → f x = 0) :
    Function.support (fun z : ℂ => evenHolderExtension alpha f z) ⊆
      closedBall (0 : ℂ) R := by
  intro z hz
  have hnorm : ‖z‖ ≤ R := by
    by_contra h
    exact hz (evenHolderExtension_eq_zero_of_norm_gt alpha f R hf z
      (lt_of_not_ge h))
  simpa only [mem_closedBall, dist_zero_right] using hnorm

theorem evenHolderExtension_hasCompactSupport
    (f : BoundedHolderSpace (X := closedUpperPlane) (F := ℝ) alpha)
    (R : ℝ)
    (hf : ∀ x : closedUpperPlane, R < ‖(x : ℂ)‖ → f x = 0) :
    HasCompactSupport (fun z : ℂ => evenHolderExtension alpha f z) := by
  change IsCompact
    (closure (Function.support
      (fun z : ℂ => evenHolderExtension alpha f z)))
  exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    isClosed_closure
    (closure_minimal
      (evenHolderExtension_support_subset_closedBall alpha f R hf)
      isClosed_closedBall)

end RadialPower.SharpSchauder
