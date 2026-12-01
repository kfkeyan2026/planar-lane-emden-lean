import GeometricErrors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.Geometric

/-- Exact cancellation from one original matching row. The remaining term
is the own harmonic remainder plus the actual other-bubble outer errors. -/
theorem matched_sum_identity {n : ℕ} (i : Fin n) (q : ℝ)
    (A b c L F H R G₀ G₁ W : Fin n → ℝ) (hA : A i≠0)
    (hm : q+c i-b i*L i+2*Real.pi*b i*R i-
      2*Real.pi*∑ j ∈ Finset.univ.erase i,(A j/A i)*b j*G₀ j=0) :
    let P := fun j=> (A j/q)*(F j-c j+b j*L j-2*Real.pi*b j*H j)-W j
    ∑ j,P j = (A i/q)*(q+F i)+
      (A i/q)*(-2*Real.pi*b i*(H i-R i)+
        2*Real.pi*∑ j ∈ Finset.univ.erase i,(A j/A i)*b j*(G₁ j-G₀ j))+
      (-W i+∑ j ∈ Finset.univ.erase i,(P j-(2*Real.pi*A j*b j/q)*G₁ j)) := by
  dsimp only
  have hs : (A i/q)*(2*Real.pi*∑ j ∈ Finset.univ.erase i,
      (A j/A i)*b j*(G₁ j-G₀ j)) =
      (∑ j ∈ Finset.univ.erase i,(2*Real.pi*A j*b j/q)*G₁ j)-
        (A i/q)*(2*Real.pi*∑ j ∈ Finset.univ.erase i,(A j/A i)*b j*G₀ j) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hA]
  have hz := congrArg (fun t:ℝ=>(A i/q)*t) hm
  rw [mul_zero] at hz
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [mul_add]
  rw [hs]
  simp only [Finset.sum_sub_distrib]
  linear_combination -hz

/-- A pair of actual finite sums retains the same exponential small factor.
The constant grows only with the number of bubbles. -/
theorem finite_remainder_pair_bound {n : ℕ} (i : Fin n)
    {C D e : ℝ} (hD : 0≤D) (he : 0≤e)
    (U V RU RV : Fin n → ℝ)
    (hown : |RU i|+|RV i|≤C*e)
    (hother : ∀j∈Finset.univ.erase i,|U j|+|V j|≤D*e) :
    |-RU i+∑j∈Finset.univ.erase i,U j|+
      |-RV i+∑j∈Finset.univ.erase i,V j|≤(C+n*D)*e := by
  have hU := abs_add_le (-RU i) (∑j∈Finset.univ.erase i,U j)
  have hV := abs_add_le (-RV i) (∑j∈Finset.univ.erase i,V j)
  have hsU := Finset.abs_sum_le_sum_abs U (Finset.univ.erase i)
  have hsV := Finset.abs_sum_le_sum_abs V (Finset.univ.erase i)
  have hs : (∑j∈Finset.univ.erase i,|U j|)+
      (∑j∈Finset.univ.erase i,|V j|)≤(n:ℝ)*(D*e) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑_j∈Finset.univ.erase i,D*e := Finset.sum_le_sum hother
      _ = ((Finset.univ.erase i).card:ℝ)*(D*e) := by simp
      _ ≤ (n:ℝ)*(D*e) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show (Finset.univ.erase i).card ≤ n from by
          simp))
        (mul_nonneg hD he)
  simp only [abs_neg] at hU hV
  nlinarith

end RadialPower.Geometric



