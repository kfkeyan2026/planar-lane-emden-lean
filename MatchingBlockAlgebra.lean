import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.Matching

def matchingDet (a b ap bp : ℝ) : ℝ :=
  a * bp - b * ap

def matchingLambda (a b ap bp Ju Jv : ℝ) : ℝ :=
  (Ju * bp - Jv * ap) / matchingDet a b ap bp

def matchingT (a b ap bp Ju Jv : ℝ) : ℝ :=
  b * (a * Jv - b * Ju) / matchingDet a b ap bp

theorem exact_inverse
    (a b ap bp e1 e2 x y : ℝ)
    (hb : b ≠ 0)
    (hD : matchingDet a b ap bp ≠ 0)
    (h1 : a * x + (ap / b) * y = e1)
    (h2 : b * x + (bp / b) * y = e2) :
    x = (bp * e1 - ap * e2) / matchingDet a b ap bp ∧
    y = b * (a * e2 - b * e1) / matchingDet a b ap bp := by
  have h1' : b * a * x + ap * y = b * e1 := by
    calc
      b * a * x + ap * y = b * (a * x + (ap / b) * y) := by
        field_simp [hb]
      _ = b * e1 := congrArg (fun z : ℝ => b * z) h1
  have h2' : b * b * x + bp * y = b * e2 := by
    calc
      b * b * x + bp * y = b * (b * x + (bp / b) * y) := by
        field_simp [hb]
      _ = b * e2 := congrArg (fun z : ℝ => b * z) h2
  constructor
  · apply (eq_div_iff hD).2
    apply mul_left_cancel₀ hb
    dsimp [matchingDet]
    linear_combination bp * h1' - ap * h2'
  · apply (eq_div_iff hD).2
    dsimp [matchingDet]
    linear_combination a * h2' - b * h1'

theorem matching_constants_solve
    (a b ap bp Ju Jv : ℝ)
    (hb : b ≠ 0)
    (hD : matchingDet a b ap bp ≠ 0) :
    a * matchingLambda a b ap bp Ju Jv +
        (ap / b) * matchingT a b ap bp Ju Jv = Ju ∧
    b * matchingLambda a b ap bp Ju Jv +
        (bp / b) * matchingT a b ap bp Ju Jv = Jv := by
  have ht :
      matchingT a b ap bp Ju Jv =
        b * ((a * Jv - b * Ju) / matchingDet a b ap bp) := by
    unfold matchingT
    exact mul_div_assoc b (a * Jv - b * Ju) (matchingDet a b ap bp)
  constructor
  · rw [ht, ← mul_assoc (ap / b) b, div_mul_cancel₀ ap hb]
    unfold matchingLambda
    calc
      a * ((Ju * bp - Jv * ap) / matchingDet a b ap bp) +
          ap * ((a * Jv - b * Ju) / matchingDet a b ap bp) =
          (a * (Ju * bp - Jv * ap) + ap * (a * Jv - b * Ju)) /
            matchingDet a b ap bp := by ring
      _ = (Ju * matchingDet a b ap bp) / matchingDet a b ap bp := by
        congr 1
        unfold matchingDet
        ring
      _ = Ju := mul_div_cancel_right₀ Ju hD
  · rw [ht, ← mul_assoc (bp / b) b, div_mul_cancel₀ bp hb]
    unfold matchingLambda
    calc
      b * ((Ju * bp - Jv * ap) / matchingDet a b ap bp) +
          bp * ((a * Jv - b * Ju) / matchingDet a b ap bp) =
          (b * (Ju * bp - Jv * ap) + bp * (a * Jv - b * Ju)) /
            matchingDet a b ap bp := by ring
      _ = (Jv * matchingDet a b ap bp) / matchingDet a b ap bp := by
        congr 1
        unfold matchingDet
        ring
      _ = Jv := mul_div_cancel_right₀ Jv hD

theorem matching_constants_unique
    (a b ap bp Ju Jv ell t : ℝ)
    (hb : b ≠ 0)
    (hD : matchingDet a b ap bp ≠ 0)
    (h1 : a * ell + (ap / b) * t = Ju)
    (h2 : b * ell + (bp / b) * t = Jv) :
    ell = matchingLambda a b ap bp Ju Jv ∧
    t = matchingT a b ap bp Ju Jv := by
  obtain ⟨hx, hy⟩ := exact_inverse a b ap bp Ju Jv ell t hb hD h1 h2
  constructor
  · unfold matchingLambda
    rw [mul_comm Ju bp, mul_comm Jv ap]
    exact hx
  · exact hy

theorem inverse_uniform_bound
    (a b ap bp e1 e2 x y d K : ℝ)
    (hb : b ≠ 0)
    (hD : matchingDet a b ap bp ≠ 0)
    (h1 : a * x + (ap / b) * y = e1)
    (h2 : b * x + (bp / b) * y = e2)
    (hd : 0 < d)
    (hdD : d ≤ |matchingDet a b ap bp|)
    (hK : 0 ≤ K)
    (ha : |a| ≤ K)
    (hbK : |b| ≤ K)
    (hap : |ap| ≤ K)
    (hbp : |bp| ≤ K) :
    |x| ≤ K * (|e1| + |e2|) / d ∧
    |y| ≤ K * K * (|e1| + |e2|) / d ∧
    |x| + |y| ≤ ((K + K * K) / d) * (|e1| + |e2|) := by
  obtain ⟨hx, hy⟩ := exact_inverse a b ap bp e1 e2 x y hb hD h1 h2
  have hE : 0 ≤ |e1| + |e2| := add_nonneg (abs_nonneg e1) (abs_nonneg e2)
  have hden : 0 < |matchingDet a b ap bp| := lt_of_lt_of_le hd hdD
  have hn1 : |bp * e1 - ap * e2| ≤ K * (|e1| + |e2|) := by
    calc
      |bp * e1 - ap * e2| ≤ |bp * e1| + |ap * e2| := abs_sub _ _
      _ = |bp| * |e1| + |ap| * |e2| := by rw [abs_mul, abs_mul]
      _ ≤ K * |e1| + K * |e2| :=
        add_le_add
          (mul_le_mul_of_nonneg_right hbp (abs_nonneg e1))
          (mul_le_mul_of_nonneg_right hap (abs_nonneg e2))
      _ = K * (|e1| + |e2|) := by ring
  have hn2 : |a * e2 - b * e1| ≤ K * (|e1| + |e2|) := by
    calc
      |a * e2 - b * e1| ≤ |a * e2| + |b * e1| := abs_sub _ _
      _ = |a| * |e2| + |b| * |e1| := by rw [abs_mul, abs_mul]
      _ ≤ K * |e2| + K * |e1| :=
        add_le_add
          (mul_le_mul_of_nonneg_right ha (abs_nonneg e2))
          (mul_le_mul_of_nonneg_right hbK (abs_nonneg e1))
      _ = K * (|e1| + |e2|) := by ring
  have hn3 : |b * (a * e2 - b * e1)| ≤ K * K * (|e1| + |e2|) := by
    calc
      |b * (a * e2 - b * e1)| = |b| * |a * e2 - b * e1| := abs_mul _ _
      _ ≤ |b| * (K * (|e1| + |e2|)) :=
        mul_le_mul_of_nonneg_left hn2 (abs_nonneg b)
      _ ≤ K * (K * (|e1| + |e2|)) :=
        mul_le_mul_of_nonneg_right hbK (mul_nonneg hK hE)
      _ = K * K * (|e1| + |e2|) := by ring
  have hxbound : |x| ≤ K * (|e1| + |e2|) / d := by
    calc
      |x| = |bp * e1 - ap * e2| / |matchingDet a b ap bp| := by
        rw [hx, abs_div]
      _ ≤ (K * (|e1| + |e2|)) / |matchingDet a b ap bp| :=
        div_le_div_of_nonneg_right hn1 hden.le
      _ ≤ K * (|e1| + |e2|) / d :=
        div_le_div_of_nonneg_left (mul_nonneg hK hE) hd hdD
  have hybound : |y| ≤ K * K * (|e1| + |e2|) / d := by
    calc
      |y| = |b * (a * e2 - b * e1)| / |matchingDet a b ap bp| := by
        rw [hy, abs_div]
      _ ≤ (K * K * (|e1| + |e2|)) / |matchingDet a b ap bp| :=
        div_le_div_of_nonneg_right hn3 hden.le
      _ ≤ K * K * (|e1| + |e2|) / d :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hK hK) hE) hd hdD
  refine ⟨hxbound, hybound, ?_⟩
  calc
    |x| + |y| ≤
        K * (|e1| + |e2|) / d + K * K * (|e1| + |e2|) / d :=
      add_le_add hxbound hybound
    _ = ((K + K * K) / d) * (|e1| + |e2|) := by ring

theorem matching_jacobian_det
    (a b ap bp : ℝ)
    (hb : b ≠ 0) :
    Matrix.det (Matrix.of ![![-a, -ap / b], ![-b, -bp / b]]) =
      matchingDet a b ap bp / b := by
  simp [Matrix.det_fin_two, matchingDet]
  field_simp [hb]
  ring

theorem matching_jacobian_det_pos
    (a b ap bp : ℝ)
    (hb : 0 < b)
    (hD : 0 < matchingDet a b ap bp) :
    0 < Matrix.det (Matrix.of ![![-a, -ap / b], ![-b, -bp / b]]) := by
  rw [matching_jacobian_det a b ap bp (ne_of_gt hb)]
  exact div_pos hD hb

end RadialPower.Matching
