import TransportUniformProfileJointC1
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

/-- True joint parameter/spatial C1 of the same finite matched cells,
including their moving centres. The profile regularity is derived at a
common physical-power threshold. -/
theorem actual_matched_cell_joint_contDiffAt
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 1 < P ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁,
    ∀ hp : 1 < p, ∀ hq : 1 < κ*p, ∀ n : ℕ,
    ∀ z : (Fin n → Plane) → Fin n → ℝ × ℝ, ∀ ξ : Fin n → Plane,
    ContDiffAt ℝ 1 z ξ → ∀ j : Fin n,
    physicalMatchingS p κ z j ξ ∈ Icc l u → ∀ x : Plane,
      ContDiffAt ℝ 1 (fun w : (Fin n → Plane) × Plane =>
        matchedCellU p κ hp hq w.1 (z w.1) j w.2) (ξ,x) ∧
      ContDiffAt ℝ 1 (fun w : (Fin n → Plane) × Plane =>
        matchedCellV p κ hp hq w.1 (z w.1) j w.2) (ξ,x) := by
  obtain ⟨P,hP,hprof⟩ := hJ.uniform_joint_C1_profile hk₀
  refine ⟨P,hP,?_⟩
  intro p hpP κ hκ hp hq n z ξ hz j hs x
  let L := physicalMatchingL p κ z j
  let S := physicalMatchingS p κ z j
  let Q₁ : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  let Q₂ : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  have hL : ContDiffAt ℝ 1 L ξ :=
    contDiffAt_const.add (Q₁.contDiff.contDiffAt.comp ξ hz)
  have hS : ContDiffAt ℝ 1 S ξ := by
    have hh := (contDiffAt_const (c := massRatioParameter globalSolution κ)).add
      ((Q₂.contDiff.contDiffAt.comp ξ hz).mul (contDiffAt_const (c := p⁻¹)))
    change ContDiffAt ℝ 1 (fun η => massRatioParameter globalSolution κ+(z η j).2*p⁻¹) ξ at hh
    change ContDiffAt ℝ 1 (fun η => massRatioParameter globalSolution κ+(z η j).2/p) ξ
    simpa only [div_eq_mul_inv] using hh
  let Y : (Fin n → Plane) × Plane → Plane := fun w =>
    Real.exp (L w.1) • (w.2-w.1 j)
  have hLp : ContDiffAt ℝ 1 (fun w : (Fin n → Plane) × Plane => L w.1) (ξ,x) :=
    ContDiffAt.comp (g := L) (f := Prod.fst) (ξ,x) hL (contDiffAt_fst : ContDiffAt ℝ 1
      (Prod.fst : (Fin n → Plane) × Plane → (Fin n → Plane)) (ξ,x))
  have hSp : ContDiffAt ℝ 1 (fun w : (Fin n → Plane) × Plane => S w.1) (ξ,x) :=
    ContDiffAt.comp (g := S) (f := Prod.fst) (ξ,x) hS (contDiffAt_fst : ContDiffAt ℝ 1
      (Prod.fst : (Fin n → Plane) × Plane → (Fin n → Plane)) (ξ,x))
  have hY : ContDiffAt ℝ 1 Y (ξ,x) := by
    exact hLp.exp.smul (contDiffAt_snd.sub
      ((ContinuousLinearMap.proj j : (Fin n → Plane) →L[ℝ] Plane).contDiff.contDiffAt.comp (ξ,x) contDiffAt_fst))
  have hpair := (hprof p hpP κ hκ (S ξ) hs
    (fun σ => globalPowerSolution p (κ*p) σ hp hq) (Y (ξ,x))).comp (ξ,x)
      (hSp.prodMk hY)
  have hAU : ContDiffAt ℝ 1 (fun w : (Fin n → Plane) × Plane =>
      amplitudeU p (κ*p) (L w.1)) (ξ,x) := by
    unfold amplitudeU
    fun_prop
  have hAV : ContDiffAt ℝ 1 (fun w : (Fin n → Plane) × Plane =>
      amplitudeV p (κ*p) (L w.1)) (ξ,x) := by
    unfold amplitudeV
    fun_prop
  have hu := (hAU.div_const (κ*p)).mul ((contDiffAt_const (c := κ*p)).add hpair.fst)
  have hv := (hAV.div_const p).mul ((contDiffAt_const (c := p)).add hpair.snd)
  have hn (w : (Fin n → Plane) × Plane) :
      ‖Y w‖ = Real.exp (L w.1)*‖w.2-w.1 j‖ := by
    simp only [Y,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  constructor
  · convert! hu using 1
    funext w
    simp only [matchedCellU,matchedProfile,Real.exp_neg,inv_inv,L,S,
      physicalMatchingL,physicalMatchingS,hn,Function.comp_apply]
  · convert! hv using 1
    funext w
    simp only [matchedCellV,matchedProfile,Real.exp_neg,inv_inv,L,S,
      physicalMatchingL,physicalMatchingS,hn,Function.comp_apply]

end RadialPower.Matching
