import GeometricErrors
import GeometricCenteredSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.Geometric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem geometricError_eq_centeredSum {n : ℕ} (A b : Fin n → ℝ)
    (H G : Plane → Plane → ℝ) (R : Plane → ℝ)
    (ξ : Fin n → Plane) (i : Fin n) (hR : H (ξ i) (ξ i)=R (ξ i)) :
    geometricError A b H G R ξ i =
      centeredSum Finset.univ
        (fun j => 2*Real.pi*(if j=i then -b i else (A j/A i)*b j))
        (fun j => if j=i then (fun x=>H x (ξ i)) else (fun x=>G x (ξ j))) (ξ i) := by
  classical
  funext x
  unfold centeredSum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hs : (∑j∈Finset.univ.erase i,
      (2*Real.pi*(if j=i then -b i else (A j/A i)*b j))*
        ((if j=i then (fun x=>H x (ξ i)) else (fun x=>G x (ξ j))) x-
          (if j=i then (fun x=>H x (ξ i)) else (fun x=>G x (ξ j))) (ξ i))) =
      2*Real.pi*∑j∈Finset.univ.erase i,
        (A j/A i)*b j*(G x (ξ j)-G (ξ i) (ξ j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [if_neg (Finset.mem_erase.mp hj).1]
    ring
  rw [hs]
  simp only [↓reduceIte,hR,geometricError]
  ring

/-- Actual spatial C1 and derivative/value bounds for the literal geometric
error, from concrete coefficient bounds and spatial kernel bounds. -/
theorem geometricError_C1_bound {n : ℕ} (A b : Fin n → ℝ)
    (H G : Plane → Plane → ℝ) (R : Plane → ℝ)
    (ξ : Fin n → Plane) (i : Fin n) (hR : H (ξ i) (ξ i)=R (ξ i))
    {U : Set Plane} (hU : IsOpen U) (hc : Convex ℝ U) (hξ : ξ i∈U)
    {D W M : ℝ} (hD : 0≤D) (hW : 0≤W) (hM : 0≤M)
    (hb : ∀j, |b j|≤D) (hA : ∀j, |A j/A i|≤W)
    (hH : ∀x∈U, ContDiffAt ℝ 1 (fun y=>H y (ξ i)) x ∧
      ‖fderiv ℝ (fun y=>H y (ξ i)) x‖≤M)
    (hG : ∀j, j≠i → ∀x∈U, ContDiffAt ℝ 1 (fun y=>G y (ξ j)) x ∧
      ‖fderiv ℝ (fun y=>G y (ξ j)) x‖≤M) :
    ∀x∈U, ContDiffAt ℝ 1 (geometricError A b H G R ξ i) x ∧
      ‖fderiv ℝ (geometricError A b H G R ξ i) x‖≤
        (n:ℝ)*(2*Real.pi*D*(1+W)*M) ∧
      |geometricError A b H G R ξ i x|≤
        ((n:ℝ)*(2*Real.pi*D*(1+W)*M))*‖x-ξ i‖ := by
  classical
  let c : Fin n→ℝ := fun j=>2*Real.pi*(if j=i then -b i else (A j/A i)*b j)
  let f : Fin n→Plane→ℝ := fun j=>if j=i then (fun x=>H x (ξ i)) else (fun x=>G x (ξ j))
  have hf : ∀j∈Finset.univ, ∀x∈U, ContDiffAt ℝ 1 (f j) x ∧
      ‖fderiv ℝ (f j) x‖≤M := by
    intro j _ x hx
    by_cases hj : j=i
    · simpa only [f,if_pos hj] using hH x hx
    · simpa only [f,if_neg hj] using hG j hj x hx
  have hcj : ∀j, |c j|≤2*Real.pi*D*(1+W) := by
    intro j
    have hp : 0≤2*Real.pi := by positivity
    have hcap : D≤D*(1+W) := by nlinarith
    have hprod : W*D≤D*(1+W) := by nlinarith
    dsimp [c]
    rw [abs_mul,abs_of_nonneg hp]
    calc
      _ ≤ 2*Real.pi*(D*(1+W)) := by
        apply mul_le_mul_of_nonneg_left _ hp
        by_cases hj : j=i
        · simpa only [if_pos hj,abs_neg] using (hb i).trans hcap
        · rw [if_neg hj,abs_mul]
          exact (mul_le_mul (hA j) (hb j) (abs_nonneg _) hW).trans hprod
      _ = _ := by ring
  have hsum : (∑j∈Finset.univ, |c j| * M)≤(n:ℝ)*(2*Real.pi*D*(1+W)*M) := by
    calc
      _ ≤ ∑_j : Fin n, 2*Real.pi*D*(1+W)*M :=
        Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hcj j) hM)
      _ = _ := by simp
  have h := centeredSum_C1_bound Finset.univ c f U (ξ i) hU hc hξ
    (fun _=>M) (fun _ _=>hM) (fun j hj x hx=>(hf j hj x hx).1)
    (fun j hj x hx=>(hf j hj x hx).2)
  rw [geometricError_eq_centeredSum A b H G R ξ i hR]
  intro x hx
  have hh := h x hx
  exact ⟨hh.1,hh.2.1.trans hsum,hh.2.2.trans
    (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))⟩

end RadialPower.Geometric
