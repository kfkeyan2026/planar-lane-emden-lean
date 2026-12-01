import MatchingResidualSmooth
import MatchingAmplitudeJoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set RadialShooting
open scoped ContDiff BigOperators
namespace RadialPower.Matching
open ProjectionCell C1Algebra
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual radial and amplitude estimates supply every small factor in the
literal matching residual. Geometry is an explicit bounded C1 input. -/
theorem ExpansionParameterInterval.uniform_actual_matching_rows
    {k₀ k₁ m l u S M : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hS : 1≤S) (hM : 0≤M) (n : ℕ) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀ (R : Plane → ℝ) (G : Plane → Plane → ℝ) (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ),
      ‖z‖≤S →
      (∀ i,BoundAt (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>R (w.1 i)) (ξ,z) M) →
      (∀ i j,i≠j → BoundAt (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>G (w.1 i) (w.1 j)) (ξ,z) M) →
      ∀ i,BoundAt (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        (matchingResidual p κ R G w.1 w.2 i).1) (ξ,z) (C/p) ∧
        BoundAt (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        (matchingResidual p κ R G w.1 w.2 i).2) (ξ,z) (C/p) := by
  classical
  have hS0 : 0≤S := zero_le_one.trans hS
  obtain ⟨P₁,D,hP₁,hD,hjet⟩ := ExpansionParameterInterval.uniform_joint_coefficient_jets
    (H := Fin n → Plane) hJ hk₀ hk hS0 n
  obtain ⟨P₂,Q,hP₂,hQ,hratio⟩ := actual_amplitude_ratios_joint_C1
    (X := (Fin n → Plane)×(Fin n → ℝ×ℝ)) hk₀ hk hS0
  let C := residualRowConstant n D Q S M
  refine ⟨max P₁ P₂,C,hP₁.trans_le (le_max_left _ _),
    residualRowConstant_pos hD.le hQ.le hS0 hM,?_⟩
  intro p κ hp hκ R G ξ z hz hR hG
  let x := (ξ,z)
  have hκ0 : 0<κ := hk₀.trans_le hκ.1
  have hp₁ : P₁≤p := (le_max_left _ _).trans hp
  have hp₂ : P₂≤p := (le_max_right _ _).trans hp
  have hp0 : 0<p := hP₁.trans_le hp₁
  have hj := (hjet p κ hp₁ hκ x hz).2.2
  have hb : 1≤radialB κ := by
    have hh := (shooting_masses_identity globalSolution (massRatioParameter_spec globalSolution hκ0).1).2.1
    change 2<radialB κ at hh
    linarith
  have hm : (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).1=
      (radialA κ,radialB κ) := entire_coefficient_mass_pair _
  let L₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ))
  let L₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ))
  let L₃ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ))
  let L₄ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ))
  have hL₁ : ‖L₁‖≤1 := (coefficient_projection_norm_le _ _
    (ContinuousLinearMap.norm_fst_le _ _ _) (ContinuousLinearMap.norm_fst_le _ _ _)).1
  have hL₂ : ‖L₂‖≤1 := (coefficient_projection_norm_le _ _
    (ContinuousLinearMap.norm_snd_le _ _ _) (ContinuousLinearMap.norm_snd_le _ _ _)).1
  have hL₃ : ‖L₃‖≤1 := (coefficient_projection_norm_le _ _
    (ContinuousLinearMap.norm_fst_le _ _ _) (ContinuousLinearMap.norm_fst_le _ _ _)).2
  have hL₄ : ‖L₄‖≤1 := (coefficient_projection_norm_le _ _
    (ContinuousLinearMap.norm_snd_le _ _ _) (ContinuousLinearMap.norm_snd_le _ _ _)).2
  have hda (i : Fin n) : BoundAt (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
      (shiftedCoefficient p κ (w.2 i).2).1.1-radialA κ) x (D/p) := by
    have hh := ((hj i).2 L₁ hL₁).1
    change BoundAt (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
      (shiftedCoefficient p κ (w.2 i).2).1.1-
      (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).1.1) x (D/p) at hh
    rw [hm] at hh
    exact hh
  have hdb (i : Fin n) : BoundAt (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
      (shiftedCoefficient p κ (w.2 i).2).1.2-radialB κ) x (D/p) := by
    have hh := ((hj i).2 L₂ hL₂).1
    change BoundAt (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
      (shiftedCoefficient p κ (w.2 i).2).1.2-
      (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).1.2) x (D/p) at hh
    rw [hm] at hh
    exact hh
  let ell (i : Fin n) := stateCoordinate (H := Fin n → Plane) i (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hell (i : Fin n) : BoundAt (ell i) x S :=
    stateCoordinate_boundAt i _ (ContinuousLinearMap.norm_fst_le _ _ _) hS hz
  have held (i : Fin n) : ‖fderiv ℝ (ell i) x‖≤1 := by
    have hh : fderiv ℝ (ell i) x=ell i := (ell i).hasFDerivAt.fderiv
    rw [hh]
    exact stateCoordinate_norm_le i _ (ContinuousLinearMap.norm_fst_le _ _ _)
  have ha (i j : Fin n) := hratio p κ (p*concentrationRate κ) hp₂ hκ
    (ell i) (ell j) x (ell i).contDiff.contDiffAt (ell j).contDiff.contDiffAt
    (held i) (held j) (hell i).2.1 (hell j).2.1
  intro i
  have hcard : (Finset.univ.erase i).card≤n := by
    simp
  have hC : residualRowConstant (Finset.univ.erase i).card D Q S M≤C :=
    residualRowConstant_mono hcard hD.le hQ.le hM
  have hdiv := div_le_div_of_nonneg_right hC hp0.le
  have hgeo (j : Fin n) (hj : j∈Finset.univ.erase i) := hG i j (Finset.ne_of_mem_erase hj).symm
  constructor
  · have hh := residual_row_bound (Finset.univ.erase i) hp0 hb hD.le hQ.le hS0 hM
      (((hj i).2 L₃ hL₃).1) (hda i) (((hj i).2 L₁ hL₁).2.2) (hell i) (hR i)
      (fun j _=>(ha i j).2.1) (fun j _=>((hj j).2 L₁ hL₁).2.1)
      (fun j _=>hda j) hgeo
    have heq : (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        (matchingResidual p κ R G w.1 w.2 i).1)=
      (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        (expandedMatchingResidual p κ R G w.1 w.2 i).1) := by
      funext w
      rw [matchingResidual_eq_expanded hp0.ne' hκ0]
    rw [heq]
    exact hh.mono hdiv
  · have hh := residual_row_bound (Finset.univ.erase i) hp0 hb hD.le hQ.le hS0 hM
      (((hj i).2 L₄ hL₄).1) (hdb i) (((hj i).2 L₂ hL₂).2.2) (hell i) (hR i)
      (fun j _=>(ha i j).2.2.2) (fun j _=>((hj j).2 L₂ hL₂).2.1)
      (fun j _=>hdb j) hgeo
    have heq : (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        (matchingResidual p κ R G w.1 w.2 i).2)=
      (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        (expandedMatchingResidual p κ R G w.1 w.2 i).2) := by
      funext w
      rw [matchingResidual_eq_expanded hp0.ne' hκ0]
    rw [heq]
    exact hh.mono hdiv

end RadialPower.Matching
