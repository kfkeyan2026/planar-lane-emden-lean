import ProjectionTripleCutoffNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem graphCutoffProfile_eq_mul_of_plateau {Ω : Set EuclideanPlane}
    {χ : ℝ → ℝ} {η ηb P : EuclideanPlane → ℝ}
    (hplateau : EqOn ηb (fun _ => 1) (tsupport η)) :
    graphCutoffProfile Ω χ η P = fun x => η x*graphCutoffProfile Ω χ ηb P x := by
  funext x
  by_cases hx : η x = 0
  · simp [graphCutoffProfile,hx]
  · have hs : x ∈ tsupport η := subset_tsupport η hx
    simp [graphCutoffProfile,hplateau hs]

/-- The inner genuine W1 size is controlled by the outer one using actual
weak uniqueness and the true compact multiplier estimate. -/
theorem graphCutoffProfile_uniform_w12Size_le {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    ∃ C : ℝ,0 < C ∧ ∀ (Ω : Set EuclideanPlane) (χ : ℝ → ℝ)
      (ηb P : EuclideanPlane → ℝ),EqOn ηb (fun _ => 1) (tsupport η) →
      ∀ (wb : DeGiorgi.MemW1pWitness 2 (graphCutoffProfile Ω χ ηb P) HalfPlane)
        (wv : DeGiorgi.MemW1pWitness 2 (graphCutoffProfile Ω χ η P) HalfPlane),
        w12Size wv ≤ C*w12Size wb := by
  obtain ⟨C,hC,hCb⟩ := compactC1MultiplyWitness_uniform_w12Size_le hη hc
  refine ⟨C,hC,?_⟩
  intro Ω χ ηb P hp wb wv
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  have he : graphCutoffProfile Ω χ η P =ᵐ[volume.restrict HalfPlane]
      (fun x => η x*graphCutoffProfile Ω χ ηb P x) :=
    Filter.Eventually.of_forall (congrFun (graphCutoffProfile_eq_mul_of_plateau hp))
  rw [w12Size_congr_ae hT wv (compactC1MultiplyWitness hT wb hη hc) he]
  exact hCb HalfPlane hT _ wb

end RadialPower.ProjectionBoundaryGeometry

namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem w22Size_le_of_hessian_l2Size_le {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    {N : ℝ} (hN : ∀ i j : Fin 2,l2Size Ω (fun x => (wd i).weakGrad x j) ≤ N) :
    w22Size w wd ≤ 3*w12Size w+4*N := by
  have hd (i : Fin 2) : w12Size (wd i) ≤ w12Size w+2*N := by
    have hv := w12Size_partial_le w i
    have h0 := hN i 0
    have h1 := hN i 1
    change l2Size Ω (fun x => w.weakGrad x i)+
      ∑ j : Fin 2,l2Size Ω (fun x => (wd i).weakGrad x j) ≤ _
    simp only [Fin.sum_univ_two]
    linarith
  have h0 := hd 0
  have h1 := hd 1
  unfold w22Size
  simp only [Fin.sum_univ_two]
  linarith

theorem hessianW22_control_lower_norms {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    (wdd : ∀ i j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) Ω)
    (wddd : ∀ i j k : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => (wdd i j).weakGrad x k) Ω)
    {N : ℝ} (hN : ∀ i j : Fin 2,w22Size (wdd i j) (wddd i j) ≤ N) :
    w22Size w wd ≤ 3*w12Size w+4*N ∧
      ∀ i : Fin 2,w22Size (wd i) (wdd i) ≤ w12Size w+4*N := by
  have hH (i j : Fin 2) : w12Size (wdd i j) ≤ N :=
    (w22Size_first_le (wdd i j) (wddd i j)).trans (hN i j)
  have hL (i j : Fin 2) : l2Size Ω (fun x => (wd i).weakGrad x j) ≤ N :=
    (w12Size_value_le (wdd i j)).trans (hH i j)
  refine ⟨w22Size_le_of_hessian_l2Size_le w wd hL,?_⟩
  intro i
  have hv := w12Size_partial_le w i
  have h0 := hL i 0
  have h1 := hL i 1
  have hh0 := hH i 0
  have hh1 := hH i 1
  change (l2Size Ω (fun x => w.weakGrad x i)+
    ∑ j : Fin 2,l2Size Ω (fun x => (wd i).weakGrad x j))+
    ∑ j : Fin 2,w12Size (wdd i j) ≤ _
  simp only [Fin.sum_univ_two]
  linarith

end RadialPower.ProjectionBoundaryRegularity
