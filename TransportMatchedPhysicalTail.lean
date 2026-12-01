import TransportPhysicalTailCurves
import TransportActualFarTailIdentity
import TransportMatchingAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set RadialShooting
namespace RadialPower.Matching
open Geometric ProjectionCell Transport
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual physical tail remainders on a differentiable matching branch,
with all curve velocities supplied by the true matching differential. -/
theorem uniform_matched_physical_tail_transport {k₀ k₁ m l u E M B ρ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hE : 0≤E) (hM : 0≤M) (hB : 0≤B) (hρ : 0<ρ) :
    ∃ P C : ℝ, 0<P ∧ 0<C ∧ ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
    ∀ hp : 1<p, ∀ hq : 1<κ*p, ∀ n : ℕ,
    ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ : Fin n → Plane,
    DifferentiableAt ℝ z ξ → ∀ j : Fin n,
    |(z ξ j).1|≤E → physicalMatchingS p κ z j ξ∈Icc l u →
    ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤M →
    ∀ v : Fin n → Plane, ‖v‖≤1 → ∀ x W : Plane, ρ≤‖x-ξ j‖ → ‖W‖≤B →
      let U := fun t : ℝ => physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j) (x+t • W)
      let V := fun t : ℝ => physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j) (x+t • W)
      HasDerivAt U (deriv U 0) 0 ∧ HasDerivAt V (deriv V 0) 0 ∧
        |U 0|+|V 0|+|deriv U 0|+|deriv V 0| ≤ C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  let D := M+B+1
  have hD : 0≤D := by dsimp [D]; positivity
  obtain ⟨P,C,hP,hC,htail⟩ := uniform_physical_tail_moving_points hJ hk₀ hk hm hE hρ hD
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hpP hκ hp hq n z ξ hz j hell hs hvel v hv x W hx hW
  let L := physicalMatchingL p κ z j
  let S := physicalMatchingS p κ z j
  let Q₁ : (Fin n → ℝ×ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  let Q₂ : (Fin n → ℝ×ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  have hL : DifferentiableAt ℝ L ξ := (Q₁.differentiableAt.comp ξ hz).const_add (p*concentrationRate κ)
  have hS : DifferentiableAt ℝ S ξ := by
    have hh := ((Q₂.differentiableAt.comp ξ hz).mul_const p⁻¹).const_add (massRatioParameter globalSolution κ)
    change DifferentiableAt ℝ (fun η => massRatioParameter globalSolution κ+(z η j).2*p⁻¹) ξ at hh
    change DifferentiableAt ℝ (fun η => massRatioParameter globalSolution κ+(z η j).2/p) ξ
    simpa only [div_eq_mul_inv] using hh
  let path := fun t : ℝ => ξ+t • v
  have hpath : HasDerivAt path v 0 := by
    simpa only [path,zero_smul,add_zero,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ
  have hLp : HasDerivAt (fun t => L (path t)) (fderiv ℝ L ξ v) 0 :=
    hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp [path])
  have hSp : HasDerivAt (fun t => S (path t)) (fderiv ℝ S ξ v) 0 :=
    hS.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp [path])
  have hξp : HasDerivAt (fun t => (path t) j) (v j) 0 := by
    simpa only [path,Pi.add_apply,Pi.smul_apply,zero_smul,add_zero,one_smul,id_eq] using
      ((hasDerivAt_id (0:ℝ)).smul_const (v j)).const_add (ξ j)
  have hXp : HasDerivAt (fun t : ℝ => x+t • W) W 0 := by
    simpa only [zero_smul,add_zero,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add x
  have happly (T : (Fin n → Plane) →L[ℝ] ℝ) : |T v|≤‖T‖ :=
    (T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hsq : 1≤p^2 := by nlinarith
  have hSN : ‖fderiv ℝ S ξ‖≤M := by
    have hh := mul_le_mul_of_nonneg_right hsq (norm_nonneg (fderiv ℝ S ξ))
    dsimp only [L,S] at *
    nlinarith [norm_nonneg (fderiv ℝ (physicalMatchingL p κ z j) ξ)]
  have hLN : ‖fderiv ℝ L ξ‖≤M := by
    have hh := mul_nonneg (sq_nonneg p) (norm_nonneg (fderiv ℝ S ξ))
    dsimp only [L,S] at *
    linarith
  have hMD : M≤D := by dsimp [D]; linarith
  have hvD : ‖v j‖≤D := ((norm_le_pi_norm v j).trans hv).trans (by dsimp [D]; linarith)
  have hWD : ‖W‖≤D := hW.trans (by dsimp [D]; linarith)
  have hh := htail p κ (S ξ) (z ξ j).1 hpP hκ hs hell
    (fun t => L (path t)) (fun t => S (path t)) (fun t => (path t) j) (fun t => x+t • W)
    (fderiv ℝ L ξ v) (fderiv ℝ S ξ v) (v j) W
    (by simpa [path] using hx) (by simp [path,L,physicalMatchingL]) (by simp [path])
    hLp hSp hξp hXp ((happly _).trans (hLN.trans hMD)) ((happly _).trans (hSN.trans hMD)) hvD hWD
  have hfunU : (fun t : ℝ => physicalRemainderU (matchedProfile p κ (z (path t) j).2 hp hq)
      (z (path t) j).1 ((path t) j) (x+t • W)) =
      (fun t => amplitudeU p (κ*p) (L (path t))/(κ*p)*
        originalValueTailU (p,(κ,S (path t))) (Real.exp (L (path t))*‖(x+t • W)-(path t) j‖)) := by
    funext t
    exact (matched_physical_tail_eq p κ (z (path t) j).2 (z (path t) j).1 hp hq ((path t) j) (x+t • W)).1
  have hfunV : (fun t : ℝ => physicalRemainderV (matchedProfile p κ (z (path t) j).2 hp hq)
      (z (path t) j).1 ((path t) j) (x+t • W)) =
      (fun t => amplitudeV p (κ*p) (L (path t))/p*
        originalValueTailV (p,(κ,S (path t))) (Real.exp (L (path t))*‖(x+t • W)-(path t) j‖)) := by
    funext t
    exact (matched_physical_tail_eq p κ (z (path t) j).2 (z (path t) j).1 hp hq ((path t) j) (x+t • W)).2
  dsimp only at hh ⊢
  rw [hfunU,hfunV]
  rw [congrFun hfunU 0,congrFun hfunV 0]
  exact hh

end RadialPower.Matching
