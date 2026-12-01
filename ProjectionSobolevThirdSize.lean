import ProjectionSobolevSecondNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine third-order size, built only from actual weak witnesses. -/
def w32Size {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    (wdd : ∀ i j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) Ω) : ℝ :=
  w22Size w wd+∑ i : Fin 2,w22Size (wd i) (wdd i)

theorem w32Size_nonneg {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    (wdd : ∀ i j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) Ω) :
    0 ≤ w32Size w wd wdd :=
  add_nonneg (w22Size_nonneg w wd) (Finset.sum_nonneg (fun _ _ => w22Size_nonneg _ _))

theorem w32Size_le_of_hessian_w12Size_le {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    (wdd : ∀ i j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) Ω)
    {N : ℝ} (hN : ∀ i j : Fin 2,w12Size (wdd i j) ≤ N) :
    w32Size w wd wdd ≤ 5*w12Size w+12*N := by
  have hd (i : Fin 2) : w12Size (wd i) ≤ w12Size w+2*N := by
    have hv := w12Size_partial_le w i
    have h0 := (w12Size_value_le (wdd i 0)).trans (hN i 0)
    have h1 := (w12Size_value_le (wdd i 1)).trans (hN i 1)
    change l2Size Ω (fun x => w.weakGrad x i)+
      ∑ j : Fin 2,l2Size Ω (fun x => (wd i).weakGrad x j) ≤ _
    simp only [Fin.sum_univ_two]
    linarith
  have h0 := hd 0
  have h1 := hd 1
  have h00 := hN 0 0
  have h01 := hN 0 1
  have h10 := hN 1 0
  have h11 := hN 1 1
  unfold w32Size w22Size
  simp only [Fin.sum_univ_two]
  linarith

end RadialPower.ProjectionBoundaryRegularity
