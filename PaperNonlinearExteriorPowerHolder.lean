import NonlinearExteriorPowerJets
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set
namespace PlanarArxiv.Construction
open RadialPower.Residual

/-- On any metric space, small-amplitude Holder data retain a uniform
superexponentially small Holder modulus after the two actual positive-part
powers. The common threshold precedes both functions; no differentiability
or sign is required of the input functions. -/
theorem uniform_small_power_holder_pair {X : Type*} [PseudoMetricSpace X]
    {C H k₀ k₁ M α : ℝ} (hC : 0 ≤ C) (_hH : 0 ≤ H)
    (hk₀ : 0 < k₀) (hM : 0 ≤ M) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      2 < p ∧ 2 < κ*p ∧ ∀ U V : X → ℝ,
      (∀ x, |U x|+|V x| ≤ C/p) →
      (∀ x y, |U x-U y|+|V x-V y| ≤ H*dist x y^α) →
      (∀ x, |(max (U x) 0)^(κ*p)|+|(max (V x) 0)^p| ≤ Real.exp (-M*p)) ∧
      (∀ x y, |(max (U x) 0)^(κ*p)-(max (U y) 0)^(κ*p)|+
          |(max (V x) 0)^p-(max (V y) 0)^p| ≤ H*Real.exp (-M*p)*dist x y^α) := by
  obtain ⟨P,hP,hjets⟩ := uniform_small_power_two_jets
    (C₀:=0) (k₁:=k₁) hC (by norm_num) hk₀ hM
  refine ⟨P,hP,?_⟩
  intro p κ hp hκ
  obtain ⟨hp2,hq2,hj⟩ := hjets p κ hp hκ
  have hparts (a b:ℝ) (hab:|a|+|b|≤C/p) :
      |(max a 0)^(κ*p)|+|(max b 0)^p|≤Real.exp (-M*p) ∧
      |deriv (fun t:ℝ=>(max t 0)^p) b|≤Real.exp (-M*p) ∧
      |deriv (fun t:ℝ=>(max t 0)^(κ*p)) a|≤Real.exp (-M*p) := by
    have hh := hj a b 0 0 hab (by simp) (by simp)
    simp only [add_zero] at hh
    have h1 := abs_nonneg ((max b 0)^p)
    have h2 := abs_nonneg ((max a 0)^(κ*p))
    have h3 := abs_nonneg (deriv (fun t:ℝ=>(max t 0)^p) b)
    have h4 := abs_nonneg (deriv (fun t:ℝ=>(max t 0)^(κ*p)) a)
    have h5 := abs_nonneg (deriv (deriv (fun t:ℝ=>(max t 0)^p)) b)
    have h6 := abs_nonneg (deriv (deriv (fun t:ℝ=>(max t 0)^(κ*p))) a)
    exact ⟨by linarith,by linarith,by linarith⟩
  have hderivP (t:ℝ) (ht:t∈Icc (-C/p) (C/p)) :
      ‖deriv (fun s:ℝ=>(max s 0)^p) t‖≤Real.exp (-M*p) := by
    have ht' : |(0:ℝ)|+|t|≤C/p := by
      rw [abs_zero,zero_add,abs_le]
      simpa only [neg_div,mem_Icc] using ht
    simpa only [Real.norm_eq_abs] using (hparts 0 t ht').2.1
  have hderivQ (t:ℝ) (ht:t∈Icc (-C/p) (C/p)) :
      ‖deriv (fun s:ℝ=>(max s 0)^(κ*p)) t‖≤Real.exp (-M*p) := by
    have ht' : |t|+|(0:ℝ)|≤C/p := by
      rw [abs_zero,add_zero,abs_le]
      simpa only [neg_div,mem_Icc] using ht
    simpa only [Real.norm_eq_abs] using (hparts t 0 ht').2.2
  refine ⟨hp2,hq2,?_⟩
  intro U V hUV hHolder
  have hU (x:X) : U x∈Icc (-C/p) (C/p) := by
    have h := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg (V x))).trans (hUV x))
    simpa only [neg_div,mem_Icc] using h
  have hV (x:X) : V x∈Icc (-C/p) (C/p) := by
    have h := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg (U x))).trans (hUV x))
    simpa only [neg_div,mem_Icc] using h
  refine ⟨fun x=>(hparts (U x) (V x) (hUV x)).1,?_⟩
  intro x y
  have hq := (convex_Icc (-C/p) (C/p)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (positive_part_power_hasDerivAt (by linarith : 1<κ*p) s).differentiableAt)
    hderivQ (hU y) (hU x)
  have hpp := (convex_Icc (-C/p) (C/p)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (positive_part_power_hasDerivAt (by linarith : 1<p) s).differentiableAt)
    hderivP (hV y) (hV x)
  simp only [Real.norm_eq_abs] at hq hpp
  have hh := mul_le_mul_of_nonneg_left (hHolder x y) (Real.exp_pos (-M*p)).le
  nlinarith only [hq,hpp,hh]

/-- The same threshold gives a common positive bound for both the supremum
and the Holder seminorm of the powered pair. -/
theorem uniform_small_power_holder_pair_common {X : Type*} [PseudoMetricSpace X]
    {C H k₀ k₁ M α : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hk₀ : 0 < k₀) (hM : 0 ≤ M) :
    ∃ P A : ℝ, 0<P ∧ 0<A ∧ ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      2<p ∧ 2<κ*p ∧ ∀ U V : X→ℝ,
      (∀x,|U x|+|V x|≤C/p) →
      (∀x y,|U x-U y|+|V x-V y|≤H*dist x y^α) →
      (∀x,|(max (U x) 0)^(κ*p)|+|(max (V x) 0)^p|≤A*Real.exp (-M*p)) ∧
      (∀x y,|(max (U x) 0)^(κ*p)-(max (U y) 0)^(κ*p)|+
        |(max (V x) 0)^p-(max (V y) 0)^p|≤A*Real.exp (-M*p)*dist x y^α) := by
  obtain ⟨P,hP,h⟩ := uniform_small_power_holder_pair (X:=X) (α:=α) (k₁:=k₁) hC hH hk₀ hM
  refine ⟨P,1+H,hP,by positivity,?_⟩
  intro p κ hp hκ
  obtain ⟨hp2,hq2,hpair⟩ := h p κ hp hκ
  refine ⟨hp2,hq2,?_⟩
  intro U V hUV hHUV
  obtain ⟨hv,hh⟩ := hpair U V hUV hHUV
  constructor
  · intro x
    exact (hv x).trans (by nlinarith only [mul_nonneg hH (Real.exp_pos (-M*p)).le])
  · intro x y
    exact (hh x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : H≤1+H) (Real.exp_pos (-M*p)).le)
      (Real.rpow_nonneg dist_nonneg _))

end PlanarArxiv.Construction

