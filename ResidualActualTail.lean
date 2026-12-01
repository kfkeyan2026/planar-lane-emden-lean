import ResidualPhysicalTail
import GeometricMatchedIdentity
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace RadialPower.Residual
open ProjectionCell Geometric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- One common constant controls every actual cell source at positive
physical distance, including the actual initial-parameter shift. -/
theorem uniform_actual_cell_tail {n : ℕ} {k₀ k₁ m l u E ρ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hE : 0 ≤ E) (hρ : 0 < ρ) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → ∀ hp : 1 < p, ∀ hq : 1 < κ*p,
      ∀ ξ : Fin n → Plane, ∀ z : Fin n → ℝ×ℝ,
      (∀ j, |(z j).1| ≤ E ∧ |(z j).2| ≤ E) → ∀ i x, ρ ≤ ‖x-ξ i‖ →
        (max (matchedCellV p κ hp hq ξ z i x) 0)^p+
          (max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p) ≤
            C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₁,C,hP₁,hC,hphys⟩ := uniform_physical_source_tail hJ hk₀ hk hm hE hρ
  obtain ⟨P₂,_hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk hE
  refine ⟨max P₁ P₂,C,hP₁.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ hp hq ξ z hz i x hx
  have hs := hshift p κ (z i).2 ((le_max_right _ _).trans hpP) hκ (hz i).2
  have hb := (hphys p κ _ (z i).1 ((le_max_left _ _).trans hpP) hκ hs (hz i).1).2.2
    (matchedProfile p κ (z i).2 hp hq) ‖x-ξ i‖ hx
  simpa only [matchedCellU,matchedCellV,div_eq_mul_inv,mul_comm] using hb

/-- Finite sums retain the actual paired-source bound without introducing
any source-smallness premise. It applies to other bubbles in a core or to
all bubbles in the exterior. -/
theorem uniform_actual_source_subset_tail {n : ℕ} {k₀ k₁ m l u E ρ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hE : 0 ≤ E) (hρ : 0 < ρ) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → ∀ hp : 1 < p, ∀ hq : 1 < κ*p,
      ∀ ξ : Fin n → Plane, ∀ z : Fin n → ℝ×ℝ,
      (∀ j, |(z j).1| ≤ E ∧ |(z j).2| ≤ E) → ∀ S : Finset (Fin n),
      ∀ x : Plane, (∀ j ∈ S, ρ ≤ ‖x-ξ j‖) →
        |∑ j ∈ S,(max (matchedCellV p κ hp hq ξ z j x) 0)^p|+
          |∑ j ∈ S,(max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p)| ≤
            C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P,B,hP,hB,htail⟩ := uniform_actual_cell_tail (n:=n) hJ hk₀ hk hm hE hρ
  refine ⟨P,(n+1)*B,hP,by positivity,?_⟩
  intro p κ hpP hκ hp hq ξ z hz S x hdist
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb := Finset.sum_le_sum (fun j hj => htail p κ hpP hκ hp hq ξ z hz j x (hdist j hj))
  have hsV : 0 ≤ ∑ j ∈ S,(max (matchedCellV p κ hp hq ξ z j x) 0)^p :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (le_max_right _ _) _)
  have hsU : 0 ≤ ∑ j ∈ S,(max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p) :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (le_max_right _ _) _)
  rw [abs_of_nonneg hsV,abs_of_nonneg hsU,←Finset.sum_add_distrib]
  have hcard : (S.card:ℝ) ≤ n+1 := by
    have hh : S.card ≤ n := by simpa using Finset.card_le_univ S
    exact_mod_cast (show S.card ≤ n+1 by omega)
  have hnonneg : 0 ≤ B*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by positivity
  calc
    _ ≤ ∑ _j ∈ S,B*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := hb
    _ = (S.card:ℝ)*(B*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) := by simp
    _ ≤ (n+1)*(B*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) :=
      mul_le_mul_of_nonneg_right hcard hnonneg
    _ = _ := by ring

end RadialPower.Residual
