import TransportUniformSpatialProfile
import TransportActualCellDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching
open ProjectionCell Geometric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual finite cell derivative is unchanged when the straight
evaluation path is replaced by any curve with the same initial velocity.
This includes paths through a bubble centre; no derivative of its norm
and no joint differentiability of a selected profile family is assumed. -/
theorem actual_matched_cell_curve_hasDerivAt
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 1<P ∧ ∀ p≥P, ∀ κ∈Icc k₀ k₁,
    ∀ hp : 1<p, ∀ hq : 1<κ*p, ∀ n : ℕ,
    ∀ z : (Fin n→Plane)→Fin n→ℝ×ℝ, ∀ ξ : Fin n→Plane,
      DifferentiableAt ℝ z ξ → ∀ j : Fin n,
      physicalMatchingS p κ z j ξ∈Icc l u →
      ∀ v : Fin n→Plane, ∀ x W : Plane, ∀ X : ℝ→Plane,
      HasDerivAt X W 0 → X 0=x →
        HasDerivAt (fun t : ℝ=>matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (X t))
          (deriv (fun t : ℝ=>matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • W)) 0) 0 ∧
        HasDerivAt (fun t : ℝ=>matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (X t))
          (deriv (fun t : ℝ=>matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • W)) 0) 0 := by
  obtain ⟨P,hP,hprof⟩ := hJ.uniform_moving_spatial_profile hk₀
  refine ⟨P,hP,?_⟩
  intro p hpP κ hκ hp hq n z ξ hz j hs v x W X hX hX0
  let L := physicalMatchingL p κ z j
  let S := physicalMatchingS p κ z j
  let path := fun t : ℝ=>ξ+t • v
  let Q₁ : (Fin n→ℝ×ℝ)→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  let Q₂ : (Fin n→ℝ×ℝ)→L[ℝ]ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  have hL : DifferentiableAt ℝ L ξ := (Q₁.differentiableAt.comp ξ hz).const_add (p*concentrationRate κ)
  have hS : DifferentiableAt ℝ S ξ := by
    have hh := ((Q₂.differentiableAt.comp ξ hz).mul_const p⁻¹).const_add (massRatioParameter globalSolution κ)
    change DifferentiableAt ℝ (fun η=>massRatioParameter globalSolution κ+(z η j).2*p⁻¹) ξ at hh
    change DifferentiableAt ℝ (fun η=>massRatioParameter globalSolution κ+(z η j).2/p) ξ
    simpa only [div_eq_mul_inv] using hh
  have hpath : HasDerivAt path v 0 := by
    simpa only [path,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ
  have hpath0 : path 0=ξ := by simp [path]
  have hLp : HasDerivAt (fun t=>L (path t)) (fderiv ℝ L ξ v) 0 :=
    hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath hpath0.symm
  have hSp : HasDerivAt (fun t=>S (path t)) (fderiv ℝ S ξ v) 0 :=
    hS.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath hpath0.symm
  have hξ : HasDerivAt (fun t=>path t j) (v j) 0 := by
    simpa only [path,Pi.add_apply,Pi.smul_apply,one_smul,id_eq] using
      ((hasDerivAt_id (0:ℝ)).smul_const (v j)).const_add (ξ j)
  let Y₀ := Real.exp (L ξ) • (x-ξ j)
  let Y' := Real.exp (L ξ) • (W-v j)+(Real.exp (L ξ)*fderiv ℝ L ξ v) • (x-ξ j)
  let a := globalPowerSolution p (κ*p) (S ξ) hp hq
  let D := fderiv ℝ (fun y : Plane=>(a.u ‖y‖,a.v ‖y‖)) Y₀ Y' +
    (fderiv ℝ S ξ v) • deriv (fun τ=>((globalPowerSolution p (κ*p) τ hp hq).u ‖Y₀‖,
      (globalPowerSolution p (κ*p) τ hp hq).v ‖Y₀‖)) (S ξ)
  let DU := amplitudeU p (κ*p) (L ξ)/(κ*p)*
    ((2*(p+1)/(p*(κ*p)-1))*fderiv ℝ L ξ v*((κ*p)+a.u ‖Y₀‖)+D.1)
  let DV := amplitudeV p (κ*p) (L ξ)/p*
    ((2*(κ*p+1)/(p*(κ*p)-1))*fderiv ℝ L ξ v*(p+a.v ‖Y₀‖)+D.2)
  have hgeneral (Z : ℝ→Plane) (hZ : HasDerivAt Z W 0) (hZ0 : Z 0=x) :
      HasDerivAt (fun t=>matchedCellU p κ hp hq (path t) (z (path t)) j (Z t)) DU 0 ∧
      HasDerivAt (fun t=>matchedCellV p κ hp hq (path t) (z (path t)) j (Z t)) DV 0 := by
    let Y := fun t=>Real.exp (L (path t)) • (Z t-path t j)
    have hY : HasDerivAt Y Y' 0 := by
      have hh := hLp.exp.smul (hZ.sub hξ)
      convert! hh using 1
      simp only [Y',Pi.sub_apply,hpath0,hZ0]
    have hY0 : Y 0=Y₀ := by simp only [Y,Y₀,hpath0,hZ0]
    have hpf := hprof p hpP κ hκ (S ξ) hs
      (fun τ=>globalPowerSolution p (κ*p) τ hp hq)
      (fun t=>S (path t)) Y (fderiv ℝ S ξ v) Y' (by rw [hpath0]) hSp hY
    simp_rw [hpath0,hY0] at hpf
    have hu0 := congrArg (fun η=>(globalPowerSolution p (κ*p) (S η) hp hq).u) hpath0
    have hv0 := congrArg (fun η=>(globalPowerSolution p (κ*p) (S η) hp hq).v) hpath0
    rw [hu0,hv0] at hpf
    change HasDerivAt (fun t=>((globalPowerSolution p (κ*p) (S (path t)) hp hq).u ‖Y t‖,
      (globalPowerSolution p (κ*p) (S (path t)) hp hq).v ‖Y t‖)) D 0 at hpf
    have hc := physical_cell_amplitude_chain hLp hpf.fst hpf.snd p (κ*p)
    have hn (t : ℝ) : ‖Y t‖=Real.exp (L (path t))*‖Z t-path t j‖ := by
      simp only [Y,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hu : (fun t=>matchedCellU p κ hp hq (path t) (z (path t)) j (Z t)) =
        (fun t=>amplitudeU p (κ*p) (L (path t))/(κ*p)*
          ((κ*p)+(globalPowerSolution p (κ*p) (S (path t)) hp hq).u ‖Y t‖)) := by
      funext t
      simp only [matchedCellU,matchedProfile,Real.exp_neg,inv_inv,L,S,
        physicalMatchingL,physicalMatchingS,hn]
    have hv : (fun t=>matchedCellV p κ hp hq (path t) (z (path t)) j (Z t)) =
        (fun t=>amplitudeV p (κ*p) (L (path t))/p*
          (p+(globalPowerSolution p (κ*p) (S (path t)) hp hq).v ‖Y t‖)) := by
      funext t
      simp only [matchedCellV,matchedProfile,Real.exp_neg,inv_inv,L,S,
        physicalMatchingL,physicalMatchingS,hn]
    rw [hu,hv]
    simpa only [DU,DV,a,hpath0,hY0,hu0,hv0] using hc
  have hline : HasDerivAt (fun t : ℝ=>x+t • W) W 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add x
  have hstraight := hgeneral (fun t : ℝ=>x+t • W) hline (by simp)
  have hactual := hgeneral X hX hX0
  rw [hstraight.1.deriv,hstraight.2.deriv]
  exact hactual

end RadialPower.Matching
