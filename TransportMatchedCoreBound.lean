import TransportActualCoreBounds
import TransportActualCellDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching
open ProjectionCell Geometric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def matchedProfileTransportVelocity {n : ℕ} (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (z : (Fin n → Plane) → Fin n → ℝ×ℝ) (ξ : Fin n → Plane)
    (j : Fin n) (v : Fin n → Plane) (x : Plane) : ℝ×ℝ :=
  let L := physicalMatchingL p κ z j
  let S := physicalMatchingS p κ z j
  let r := Real.exp (L ξ)*‖x-ξ j‖
  let a := matchedProfile p κ (z ξ j).2 hp hq
  (fderiv ℝ L ξ v*r) • (deriv a.u r,deriv a.v r)+fderiv ℝ S ξ v •
    deriv (fun σ => ((globalPowerSolution p (κ*p) σ hp hq).u r,
      (globalPowerSolution p (κ*p) σ hp hq).v r)) (S ξ)

/-- A reusable bound on the literal matched cell, with only the transparent
matching-value and matching-velocity bounds supplied by its canonical branch. -/
theorem uniform_matched_core_transport_bound {k₀ k₁ m l u E R M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hE : 0 ≤ E) (hM : 0 ≤ M) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁,
    ∀ hp : 1 < p, ∀ hq : 1 < κ*p, ∀ n : ℕ,
    ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ : Fin n → Plane,
    DifferentiableAt ℝ z ξ → ∀ j : Fin n,
    |(z ξ j).1| ≤ E → physicalMatchingS p κ z j ξ ∈ Icc l u →
    ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+
      p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖ ≤ M →
    ∀ v : Fin n → Plane, ‖v‖ ≤ 1 → ∀ x : Plane, ‖x-ξ j‖ ≤ R →
    let D := matchedProfileTransportVelocity p κ hp hq z ξ j v x
    |D.1|+|D.2| ≤ C ∧
    |deriv (fun t : ℝ => matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) j
      (x+t • v j)) 0|+
    |deriv (fun t : ℝ => matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) j
      (x+t • v j)) 0| ≤ C/p := by
  obtain ⟨P₀,C,hP₀,hC,hbound⟩ := uniform_actual_core_transport_bounds
    (R := R) hJ hk₀ hk hm hE hM
  obtain ⟨P₁,hP₁,hderiv⟩ := uniform_actual_matched_cell_transport hJ hk₀
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p hpP κ hκ hp hq n z ξ hz j hell hs hvel v hv x hx
  have hp₀ := (le_max_left P₀ P₁).trans hpP
  have hp₁ := (le_max_right P₀ P₁).trans hpP
  have happly (T : (Fin n → Plane) →L[ℝ] ℝ) : |T v| ≤ ‖T‖ := by
    exact (T.le_opNorm v).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg T)).trans_eq (mul_one _))
  have hv' : |fderiv ℝ (physicalMatchingL p κ z j) ξ v|+
      p^2*|fderiv ℝ (physicalMatchingS p κ z j) ξ v| ≤ M :=
    (add_le_add (happly _) (mul_le_mul_of_nonneg_left (happly _) (sq_nonneg p))).trans hvel
  have hh := hbound p κ (physicalMatchingS p κ z j ξ) (z ξ j).1 hp₀ hκ hs hell
    (fun σ => globalPowerSolution p (κ*p) σ hp hq) (ξ j) x hx
    (fderiv ℝ (physicalMatchingL p κ z j) ξ v)
    (fderiv ℝ (physicalMatchingS p κ z j) ξ v) hv'
  have hd := hderiv p hp₁ κ hκ hp hq n z ξ hz j hs v x
  dsimp only at hd
  rw [hd.1.deriv,hd.2.deriv]
  simpa only [matchedProfileTransportVelocity,matchedProfile,physicalMatchingL,
    physicalMatchingS,DiskRadialFamily.scalingAlpha,DiskRadialFamily.scalingBeta] using hh

end RadialPower.Matching
