import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open scoped BigOperators

namespace RadialPower.ConstructedNondegenerate

theorem finite_matrix_bijective_of_near_scalar
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℝ) {g e : ℝ} (_he : 0 ≤ e)
    (hgap : (Fintype.card ι : ℝ) * e < |g|)
    (hM : ∀ i j, |M i j - (if i = j then g else 0)| ≤ e) :
    Function.Bijective (fun x : ι → ℝ => fun i => ∑ j, M i j * x j) := by
  let A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => ∑ j, M i j * x j
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  have hkernel : ∀ x : ι → ℝ, A x = 0 → x = 0 := by
    intro x hx
    let S : ℝ := ∑ j, |x j|
    have hSnonneg : 0 ≤ S := by
      exact Finset.sum_nonneg fun j _ => abs_nonneg (x j)
    have hrow : ∀ i, |g| * |x i| ≤ e * S := by
      intro i
      have hzero : (∑ j, M i j * x j) = 0 := congrFun hx i
      have hscalar :
          (∑ j, (if i = j then g else 0) * x j) = g * x i := by
        simp
      have herr :
          (∑ j, (M i j - (if i = j then g else 0)) * x j) =
            -(g * x i) := by
        calc
          _ = (∑ j, M i j * x j) -
              ∑ j, (if i = j then g else 0) * x j := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro j _
                ring
          _ = -(g * x i) := by
            rw [hzero, hscalar]
            ring
      calc
        |g| * |x i| =
            |∑ j, (M i j - (if i = j then g else 0)) * x j| := by
              rw [herr, abs_neg, abs_mul]
        _ ≤ ∑ j, |(M i j - (if i = j then g else 0)) * x j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |M i j - (if i = j then g else 0)| * |x j| := by
          simp_rw [abs_mul]
        _ ≤ ∑ j, e * |x j| := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg (x j))
        _ = e * S := by
          rw [← Finset.mul_sum]
    have hsum :
        (∑ i, |g| * |x i|) ≤ ∑ _i : ι, e * S := by
      exact Finset.sum_le_sum fun i _ => hrow i
    have hbound : |g| * S ≤ (Fintype.card ι : ℝ) * e * S := by
      calc
        |g| * S = ∑ i, |g| * |x i| := by
          exact Finset.mul_sum _ _ _
        _ ≤ ∑ _i : ι, e * S := hsum
        _ = (Fintype.card ι : ℝ) * e * S := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have hS : S = 0 := by
      by_contra hne
      have hpos : 0 < S := lt_of_le_of_ne hSnonneg (Ne.symm hne)
      have hstrict := mul_lt_mul_of_pos_right hgap hpos
      exact (not_lt_of_ge hbound) hstrict
    funext i
    change x i = 0
    apply abs_eq_zero.mp
    have hle : |x i| ≤ S :=
      Finset.single_le_sum
        (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    rw [hS] at hle
    exact le_antisymm hle (abs_nonneg (x i))
  have hinj : Function.Injective A := by
    intro x y hxy
    have hz : A (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hkernel (x - y) hz)
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A)).mp hinj
  exact ⟨hinj, hsurj⟩

theorem row_scaled_matrix_bijective_of_near_scalar
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℝ) (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    {g e : ℝ} (he : 0 ≤ e)
    (hgap : (Fintype.card ι : ℝ) * e < |g|)
    (hM : ∀ i j, |w i * M i j - (if i = j then g else 0)| ≤ e) :
    Function.Bijective (fun x : ι → ℝ => fun i => ∑ j, M i j * x j) := by
  have hscaled :=
    finite_matrix_bijective_of_near_scalar
      (fun i j => w i * M i j) he hgap hM
  have hfactor : ∀ (x : ι → ℝ) (i : ι),
      (∑ j, (w i * M i j) * x j) =
        w i * ∑ j, M i j * x j := by
    intro x i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · intro x y hxy
    apply hscaled.injective
    funext i
    change (∑ j, (w i * M i j) * x j) =
      ∑ j, (w i * M i j) * y j
    rw [hfactor x i, hfactor y i]
    exact congrArg (fun z : ι → ℝ => w i * z i) hxy
  · intro y
    obtain ⟨x, hx⟩ := hscaled.surjective (fun i => w i * y i)
    refine ⟨x, ?_⟩
    funext i
    have hi : (∑ j, (w i * M i j) * x j) = w i * y i :=
      congrFun hx i
    rw [hfactor x i] at hi
    exact (mul_left_cancel₀ (hw i)) hi

end RadialPower.ConstructedNondegenerate
