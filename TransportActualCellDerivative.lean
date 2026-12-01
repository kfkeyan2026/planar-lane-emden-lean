import TransportUniformProfileMoving
import TransportAmplitudeChain
import TransportMatchingAlgebra
import GeometricMatchedIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching
open ProjectionCell Geometric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Exact transport of the literal finite-power cells along simultaneous
center/evaluation translations. The profile chain rule and exponential
amplitude derivative are both derived internally, including at the center. -/
theorem uniform_actual_matched_cell_transport
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 1 < P ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁,
    ∀ hp : 1 < p, ∀ hq : 1 < κ*p, ∀ n : ℕ,
    ∀ z : (Fin n → Plane) → (Fin n → ℝ × ℝ), ∀ ξ : Fin n → Plane,
      DifferentiableAt ℝ z ξ → ∀ j : Fin n,
      physicalMatchingS p κ z j ξ ∈ Icc l u →
      ∀ v : Fin n → Plane, ∀ x : Plane,
      let L := physicalMatchingL p κ z j
      let S := physicalMatchingS p κ z j
      let R := Real.exp (L ξ)*‖x-ξ j‖
      let a := matchedProfile p κ (z ξ j).2 hp hq
      let dL := fderiv ℝ L ξ v
      let dS := fderiv ℝ S ξ v
      let D := (dL*R) • (deriv a.u R,deriv a.v R) + dS •
        deriv (fun σ => ((globalPowerSolution p (κ*p) σ hp hq).u R,
          (globalPowerSolution p (κ*p) σ hp hq).v R)) (S ξ)
      HasDerivAt (fun t : ℝ => matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) j
          (x+t • v j))
        (amplitudeU p (κ*p) (L ξ)/(κ*p) *
          ((2*(p+1)/(p*(κ*p)-1))*dL*((κ*p)+a.u R)+D.1)) 0 ∧
      HasDerivAt (fun t : ℝ => matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) j
          (x+t • v j))
        (amplitudeV p (κ*p) (L ξ)/p *
          ((2*((κ*p)+1)/(p*(κ*p)-1))*dL*(p+a.v R)+D.2)) 0 := by
  obtain ⟨P,hP,hprofile⟩ := hJ.uniform_moving_profile hk₀
  refine ⟨P,hP,?_⟩
  intro p hpP κ hκ hp hq n z ξ hz j hS v x
  dsimp only
  let L := physicalMatchingL p κ z j
  let S := physicalMatchingS p κ z j
  let Q₁ : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  let Q₂ : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  have hL : DifferentiableAt ℝ L ξ :=
    (Q₁.differentiableAt.comp ξ hz).const_add (p*concentrationRate κ)
  have hS' : DifferentiableAt ℝ S ξ := by
    have hh :=
      ((Q₂.differentiableAt.comp ξ hz).mul_const p⁻¹).const_add
        (massRatioParameter globalSolution κ)
    change DifferentiableAt ℝ (fun η =>
      massRatioParameter globalSolution κ+(z η j).2*p⁻¹) ξ at hh
    change DifferentiableAt ℝ (fun η =>
      massRatioParameter globalSolution κ+(z η j).2/p) ξ
    simpa only [div_eq_mul_inv] using hh
  let path := fun t : ℝ => ξ+t • v
  have hpath : HasDerivAt path v 0 := by
    simpa only [path,zero_smul,add_zero,one_smul,id_eq] using
      ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ
  have hLp : HasDerivAt (fun t => L (path t)) (fderiv ℝ L ξ v) 0 :=
    hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp [path])
  have hSp : HasDerivAt (fun t => S (path t)) (fderiv ℝ S ξ v) 0 :=
    hS'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp [path])
  let rad := fun t => Real.exp (L (path t))*‖x-ξ j‖
  have hrad : HasDerivAt rad
      ((fderiv ℝ L ξ v)*(Real.exp (L ξ)*‖x-ξ j‖)) 0 := by
    have hh := hLp.exp.mul_const ‖x-ξ j‖
    change HasDerivAt rad _ 0 at hh
    exact hh.congr_deriv (by simp only [path,zero_smul,add_zero]; ring)
  have hnonneg : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ rad t :=
    Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hpf := hprofile p hpP κ hκ (S ξ) hS
    (fun σ => globalPowerSolution p (κ*p) σ hp hq)
    (fun t => S (path t)) rad (fderiv ℝ S ξ v)
    ((fderiv ℝ L ξ v)*(Real.exp (L ξ)*‖x-ξ j‖))
    (by simp [path]) hSp hrad hnonneg
  have hpath0 : path (0:ℝ)=ξ := by simp [path]
  simp_rw [hpath0] at hpf
  have hcell := physical_cell_amplitude_chain hLp hpf.fst hpf.snd p (κ*p)
  dsimp only [rad] at hcell
  simp_rw [hpath0] at hcell
  have hu0 := congrArg (fun η => (globalPowerSolution p (κ*p) (S η) hp hq).u) hpath0
  have hv0 := congrArg (fun η => (globalPowerSolution p (κ*p) (S η) hp hq).v) hpath0
  rw [hu0,hv0] at hcell
  have hdist (t : ℝ) : (x+t • v j)-(path t) j=x-ξ j := by
    simp only [path,Pi.add_apply,Pi.smul_apply]
    abel
  have hfunU : (fun t => matchedCellU p κ hp hq (path t) (z (path t)) j (x+t • v j)) =
      (fun t => amplitudeU p (κ*p) (L (path t))/(κ*p) *
        ((κ*p)+(globalPowerSolution p (κ*p) (S (path t)) hp hq).u (rad t))) := by
    funext t
    simp only [matchedCellU,matchedProfile,hdist,Real.exp_neg,inv_inv,L,S,
      physicalMatchingL,physicalMatchingS,rad]
  have hfunV : (fun t => matchedCellV p κ hp hq (path t) (z (path t)) j (x+t • v j)) =
      (fun t => amplitudeV p (κ*p) (L (path t))/p *
        (p+(globalPowerSolution p (κ*p) (S (path t)) hp hq).v (rad t))) := by
    funext t
    simp only [matchedCellV,matchedProfile,hdist,Real.exp_neg,inv_inv,L,S,
      physicalMatchingL,physicalMatchingS,rad]
  constructor
  · rw [show (fun t => matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • v j)) = _
      from hfunU]
    convert! hcell.1 using 1
  · rw [show (fun t => matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • v j)) = _
      from hfunV]
    convert! hcell.2 using 1

end RadialPower.Matching
