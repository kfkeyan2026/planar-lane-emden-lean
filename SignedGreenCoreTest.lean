import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 6000000

noncomputable section

open Set MeasureTheory Function
open scoped BigOperators

namespace RadialPower.SignedGreen

private theorem integral_abs_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u v : X → ℝ)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (h : ∀ᵐ x ∂μ, |u x| ≤ v x) :
    |∫ x, u x ∂μ| ≤ ∫ x, v x ∂μ := by
  calc
    |∫ x, u x ∂μ| ≤ ∫ x, |u x| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := u) (μ := μ))
    _ ≤ ∫ x, v x ∂μ :=
      integral_mono_ae
        (by simpa only [Real.norm_eq_abs] using hu.norm) hv h

theorem finite_core_test_bound {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (f ψ : X → ℝ) (s : I → Set X) (c : I → ℝ)
    {B ε : ℝ} (_hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf : Integrable f μ) (hψ : AEStronglyMeasurable ψ μ)
    (hψB : ∀ᵐ x ∂μ, |ψ x| ≤ B)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (hloc : ∀ i, ∀ x ∈ s i, |ψ x - c i| ≤ ε) :
    |∫ x, ψ x * f x ∂μ| ≤
      ε * (∫ x, |f x| ∂μ) +
      B * (∫ x in (⋃ i, s i)ᶜ, |f x| ∂μ) +
      ∑ i, |c i| * |∫ x in s i, f x ∂μ| := by
  classical
  let g : X → ℝ := fun x => ψ x * f x
  let U : Set X := ⋃ i, s i
  have hU : MeasurableSet U := MeasurableSet.iUnion hs
  have hg : Integrable g μ := by
    exact hf.bdd_mul hψ
      (by simpa only [Real.norm_eq_abs] using hψB)
  have ha : Integrable (fun x => |f x|) μ := by
    simpa only [Real.norm_eq_abs] using hf.norm

  have hcore (i : I) :
      |∫ x in s i, g x ∂μ| ≤
        ε * (∫ x in s i, |f x| ∂μ) +
        |c i| * |∫ x in s i, f x ∂μ| := by
    let r : X → ℝ := fun x => g x - c i * f x
    have hr : IntegrableOn r (s i) μ :=
      hg.integrableOn.sub (hf.const_mul (c i)).integrableOn
    have hrbound :
        |∫ x in s i, r x ∂μ| ≤
          ε * (∫ x in s i, |f x| ∂μ) := by
      calc
        |∫ x in s i, r x ∂μ| ≤
            ∫ x in s i, ε * |f x| ∂μ := by
          apply integral_abs_bound (μ.restrict (s i)) r
            (fun x => ε * |f x|) hr
            (ha.const_mul ε).integrableOn
          filter_upwards [ae_restrict_mem (hs i)] with x hx
          change |ψ x * f x - c i * f x| ≤ ε * |f x|
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hloc i x hx) (abs_nonneg _)
        _ = ε * (∫ x in s i, |f x| ∂μ) := integral_const_mul _ _
    have hrint :
        (∫ x in s i, r x ∂μ) =
          (∫ x in s i, g x ∂μ) -
            c i * (∫ x in s i, f x ∂μ) := by
      dsimp [r]
      rw [integral_sub hg.integrableOn
        (hf.const_mul (c i)).integrableOn, integral_const_mul]
    calc
      |∫ x in s i, g x ∂μ| =
          |(∫ x in s i, r x ∂μ) +
            c i * (∫ x in s i, f x ∂μ)| := by
        congr 1
        linarith [hrint]
      _ ≤ |∫ x in s i, r x ∂μ| +
          |c i * (∫ x in s i, f x ∂μ)| := abs_add_le _ _
      _ ≤ ε * (∫ x in s i, |f x| ∂μ) +
          |c i| * |∫ x in s i, f x ∂μ| := by
        rw [abs_mul]
        exact add_le_add hrbound le_rfl

  have hcompl :
      |∫ x in Uᶜ, g x ∂μ| ≤ B * (∫ x in Uᶜ, |f x| ∂μ) := by
    calc
      |∫ x in Uᶜ, g x ∂μ| ≤ ∫ x in Uᶜ, B * |f x| ∂μ := by
        apply integral_abs_bound (μ.restrict Uᶜ) g
          (fun x => B * |f x|) hg.integrableOn
          (ha.const_mul B).integrableOn
        filter_upwards [ae_restrict_of_ae hψB] with x hx
        change |ψ x * f x| ≤ B * |f x|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = B * (∫ x in Uᶜ, |f x| ∂μ) := integral_const_mul _ _

  have hsplit :
      (∫ x in U, g x ∂μ) + (∫ x in Uᶜ, g x ∂μ) =
        ∫ x, g x ∂μ := by
    simpa only [univ_inter, compl_eq_univ_sdiff, Measure.restrict_univ] using
      (integral_inter_add_sdiff hU
        (show IntegrableOn g univ μ from hg.integrableOn))
  have hasplit :
      (∫ x in U, |f x| ∂μ) + (∫ x in Uᶜ, |f x| ∂μ) =
        ∫ x, |f x| ∂μ := by
    simpa only [univ_inter, compl_eq_univ_sdiff, Measure.restrict_univ] using
      (integral_inter_add_sdiff hU
        (show IntegrableOn (fun x => |f x|) univ μ from ha.integrableOn))
  have hmass :
      (∫ x in U, |f x| ∂μ) ≤ ∫ x, |f x| ∂μ := by
    have hn : 0 ≤ ∫ x in Uᶜ, |f x| ∂μ :=
      integral_nonneg (fun x => abs_nonneg (f x))
    linarith

  have hgUnion :
      (∫ x in U, g x ∂μ) = ∑ i, ∫ x in s i, g x ∂μ :=
    integral_iUnion_fintype hs hd (fun _ => hg.integrableOn)
  have haUnion :
      (∫ x in U, |f x| ∂μ) = ∑ i, ∫ x in s i, |f x| ∂μ :=
    integral_iUnion_fintype hs hd (fun _ => ha.integrableOn)
  have hsum :
      |∫ x in U, g x ∂μ| ≤
        ε * (∫ x in U, |f x| ∂μ) +
          ∑ i, |c i| * |∫ x in s i, f x ∂μ| := by
    rw [hgUnion, haUnion]
    calc
      |∑ i, ∫ x in s i, g x ∂μ| ≤
          ∑ i, |∫ x in s i, g x ∂μ| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le (s := Finset.univ)
            (f := fun i => ∫ x in s i, g x ∂μ))
      _ ≤ ∑ i, (ε * (∫ x in s i, |f x| ∂μ) +
          |c i| * |∫ x in s i, f x ∂μ|) :=
        Finset.sum_le_sum (fun i _ => hcore i)
      _ = ε * (∑ i, ∫ x in s i, |f x| ∂μ) +
          ∑ i, |c i| * |∫ x in s i, f x ∂μ| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

  change |∫ x, g x ∂μ| ≤ _
  rw [← hsplit]
  calc
    |(∫ x in U, g x ∂μ) + (∫ x in Uᶜ, g x ∂μ)| ≤
        |∫ x in U, g x ∂μ| + |∫ x in Uᶜ, g x ∂μ| :=
      abs_add_le _ _
    _ ≤ (ε * (∫ x in U, |f x| ∂μ) +
        ∑ i, |c i| * |∫ x in s i, f x ∂μ|) +
        B * (∫ x in Uᶜ, |f x| ∂μ) :=
      add_le_add hsum hcompl
    _ ≤ ε * (∫ x, |f x| ∂μ) +
        B * (∫ x in Uᶜ, |f x| ∂μ) +
        ∑ i, |c i| * |∫ x in s i, f x ∂μ| := by
      have hm := mul_le_mul_of_nonneg_left hmass hε
      linarith

end RadialPower.SignedGreen
