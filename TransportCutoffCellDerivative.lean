import TransportAdvectedCoreBounds
import TransportCutoffRadius
import TransportActualCellDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching
open ProjectionCell Geometric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def matchedNormalizedPair {n : ℕ} (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (j : Fin n) (x : Plane) : ℝ×ℝ :=
  let a := matchedProfile p κ (z j).2 hp hq
  let r := Real.exp (p*concentrationRate κ+(z j).1)*‖x-ξ j‖
  (a.u r,a.v r)

/-- Genuine profile and physical-cell transport for any bounded evaluation
velocity equal to the core translation near its center. The norm cusp is
removed by that exact equality, and far velocities use actual radial flux. -/
theorem uniform_matched_advected_transport {k₀ k₁ m l u E R M B ρ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hE : 0≤E) (hM : 0≤M) (hB : 0≤B) (hρ : 0<ρ) :
    ∃ P C : ℝ, 1<P ∧ 0<C ∧ ∀ p ≥ P, ∀ κ∈Icc k₀ k₁,
    ∀ hp : 1<p, ∀ hq : 1<κ*p, ∀ n : ℕ,
    ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ : Fin n → Plane,
    DifferentiableAt ℝ z ξ → ∀ j : Fin n,
    |(z ξ j).1|≤E → physicalMatchingS p κ z j ξ∈Icc l u →
    ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤M →
    ∀ v : Fin n → Plane, ‖v‖≤1 → ∀ x W : Plane, ‖x-ξ j‖≤R → ‖W‖≤B →
    (‖x-ξ j‖<ρ → W=v j) →
      let prof := fun t : ℝ => matchedNormalizedPair p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • W)
      let cu := fun t : ℝ => matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • W)
      let cv := fun t : ℝ => matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • W)
      HasDerivAt prof (deriv prof 0) 0 ∧
      |(deriv prof 0).1|+|(deriv prof 0).2|≤C ∧
      HasDerivAt cu (deriv cu 0) 0 ∧ HasDerivAt cv (deriv cv 0) 0 ∧
      |deriv cu 0|+|deriv cv 0|≤C/p := by
  obtain ⟨P₀,C,hP₀,hC,hbound⟩ := uniform_actual_advected_transport_bounds
    (R := R) hJ hk₀ hk hm hE hM (show 0≤(B+1)/ρ by positivity)
  obtain ⟨P₁,hP₁,hprofile⟩ := hJ.uniform_moving_profile hk₀
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p hpP κ hκ hp hq n z ξ hz j hell hs hvel v hv x W hx hW hnear
  dsimp only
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
  obtain ⟨γ,hγ,hrad⟩ := cutoff_radius_hasDerivAt hLp hρ hB x (ξ j) W (v j) hW
    ((norm_le_pi_norm v j).trans hv) hnear
  let rad := fun t : ℝ => Real.exp (L (path t))*‖(x+t • W)-(path t) j‖
  have hpath0 : path (0:ℝ)=ξ := by simp [path]
  have hrad' : HasDerivAt rad
      ((fderiv ℝ L ξ v+γ)*(Real.exp (L ξ)*‖x-ξ j‖)) 0 := by
    simpa only [rad,path,Pi.add_apply,Pi.smul_apply,zero_smul,add_zero] using hrad
  have hnonneg : ∀ᶠ t in 𝓝 (0:ℝ), 0≤rad t :=
    Filter.Eventually.of_forall (fun t => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hpf := hprofile p ((le_max_right P₀ P₁).trans hpP) κ hκ (S ξ) hs
    (fun σ => globalPowerSolution p (κ*p) σ hp hq)
    (fun t => S (path t)) rad (fderiv ℝ S ξ v)
    ((fderiv ℝ L ξ v+γ)*(Real.exp (L ξ)*‖x-ξ j‖))
    (by simp [path]) hSp hrad' hnonneg
  simp_rw [hpath0] at hpf
  have hcell := physical_cell_amplitude_chain hLp hpf.fst hpf.snd p (κ*p)
  dsimp only [rad] at hcell hpf
  simp_rw [hpath0] at hcell hpf
  have _hfunP : (fun t => matchedNormalizedPair p κ hp hq (path t) (z (path t)) j (x+t • W)) =
      (fun t => ((globalPowerSolution p (κ*p) (S (path t)) hp hq).u (rad t),
        (globalPowerSolution p (κ*p) (S (path t)) hp hq).v (rad t))) := by
    rfl
  have hfunU : (fun t => matchedCellU p κ hp hq (path t) (z (path t)) j (x+t • W)) =
      (fun t => amplitudeU p (κ*p) (L (path t))/(κ*p)*
        ((κ*p)+(globalPowerSolution p (κ*p) (S (path t)) hp hq).u (rad t))) := by
    funext t
    simp only [matchedCellU,matchedProfile,Real.exp_neg,inv_inv,L,S,physicalMatchingL,physicalMatchingS,rad]
  have hfunV : (fun t => matchedCellV p κ hp hq (path t) (z (path t)) j (x+t • W)) =
      (fun t => amplitudeV p (κ*p) (L (path t))/p*
        (p+(globalPowerSolution p (κ*p) (S (path t)) hp hq).v (rad t))) := by
    funext t
    simp only [matchedCellV,matchedProfile,Real.exp_neg,inv_inv,L,S,physicalMatchingL,physicalMatchingS,rad]
  have happly (T : (Fin n → Plane) →L[ℝ] ℝ) : |T v|≤‖T‖ :=
    (T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hv' : |fderiv ℝ L ξ v|+p^2*|fderiv ℝ S ξ v|≤M :=
    (add_le_add (happly _) (mul_le_mul_of_nonneg_left (happly _) (sq_nonneg p))).trans hvel
  have hn := hbound p κ (S ξ) (z ξ j).1 ((le_max_left P₀ P₁).trans hpP) hκ hs hell
    (fun σ => globalPowerSolution p (κ*p) σ hp hq) (ξ j) x hx
    (fderiv ℝ L ξ v) (fderiv ℝ S ξ v) γ hv' hγ
  repeat rw [hpath0] at hpf hcell
  have hpD := hpf
  change HasDerivAt (fun t => matchedNormalizedPair p κ hp hq (path t) (z (path t)) j (x+t • W)) _ 0 at hpD
  have huD := hcell.1
  change HasDerivAt (fun t => amplitudeU p (κ*p) (L (path t))/(κ*p)*
        ((κ*p)+(globalPowerSolution p (κ*p) (S (path t)) hp hq).u (rad t))) _ 0 at huD
  rw [← hfunU] at huD
  have hvD := hcell.2
  change HasDerivAt (fun t => amplitudeV p (κ*p) (L (path t))/p*
        (p+(globalPowerSolution p (κ*p) (S (path t)) hp hq).v (rad t))) _ 0 at hvD
  rw [← hfunV] at hvD
  refine ⟨hpD.differentiableAt.hasDerivAt,?_,huD.differentiableAt.hasDerivAt,hvD.differentiableAt.hasDerivAt,?_⟩
  · rw [show deriv (fun t => matchedNormalizedPair p κ hp hq (path t) (z (path t)) j (x+t • W)) 0 = _ from hpD.deriv]
    simpa only [rad,path,hpath0,zero_smul,add_zero,L,S,physicalMatchingL,physicalMatchingS] using hn.1
  · rw [show deriv (fun t => matchedCellU p κ hp hq (path t) (z (path t)) j (x+t • W)) 0 = _ from huD.deriv,
      show deriv (fun t => matchedCellV p κ hp hq (path t) (z (path t)) j (x+t • W)) 0 = _ from hvD.deriv]
    simpa only [rad,path,hpath0,zero_smul,add_zero,L,S,physicalMatchingL,physicalMatchingS,
      DiskRadialFamily.scalingAlpha,DiskRadialFamily.scalingBeta] using hn.2

end RadialPower.Matching



