import ReducedActualCorrectionMovingGradient
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedAugmentedMovingGradient
import PaperReducedActualCorrectionGradientFamily
import PaperNonlinearCorrectedClassical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge TransportCorrection
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- For the same canonical actual family, all coefficient curves and source
identities are internal. An actual C1 ambient correction from Proposition 5.3
therefore has the genuine moving-gradient derivatives required by 5.4. -/
theorem actual_correction_moving_gradients {N : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u η C : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hH : 0≤H)
    {K : Set (Fin N → Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations N Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1) :
    ∃ P : ℝ,0<P ∧ ∀ p≥P,
    ∀ d : (Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
    (∀ t,(d t).p=p) → (∀ t,(d t).κ=t.1) → (∀ t,(d t).ξ=t.2) →
    (∀ t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
    ∀ w : ∀ t,ActualNonlinearCorrection (d t) χ η C,
    ∀ κ : Icc k₀ k₁,
    ∀ Z : (Fin N → Plane) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ),
    (∀ ξ:K,Z ξ=((closedContinuousDatum hb (w (κ,ξ)).φ (w (κ,ξ)).hφ.continuousOn,
      closedContinuousDatum hb (w (κ,ξ)).ψ (w (κ,ξ)).hψ.continuousOn),(w (κ,ξ)).c)) →
    ContDiffOn ℝ 1 Z (interior K) →
    ∀ ξ:K,(ξ:Fin N → Plane)∈interior K → ∀ ν:Fin N → Plane,
    ∀ X:ℝ → Plane,∀ v:Plane,HasDerivAt X v 0 → X 0∈Ω →
    let Zc := fun t:ℝ => Z (ξ+t • ν)
    HasDerivAt (fun t => fderiv ℝ (closedDatumExtension (Zc t).1.1) (X t))
      (fderiv ℝ (fun y => closedDatumExtension (deriv (fun t => (Zc t).1.1) 0) y+
        fderiv ℝ (closedDatumExtension (Zc 0).1.1) y v) (X 0)) 0 ∧
    HasDerivAt (fun t => fderiv ℝ (closedDatumExtension (Zc t).1.2) (X t))
      (fderiv ℝ (fun y => closedDatumExtension (deriv (fun t => (Zc t).1.2) 0) y+
        fderiv ℝ (closedDatumExtension (Zc 0).1.2) y v) (X 0)) 0 := by
  classical
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨G,_hcompact,hG⟩ := exists_compact_dirichlet_operator_graph hΩ hb hgraph
  obtain ⟨P₀,hP₀,hcoeff⟩ := actual_family_coefficients_contDiffOn hΩ hb hgraph hJ hk₀ hk hH
    hK hsub hχ hnear G hG
  refine ⟨max P₀ (max 2 (2/k₀)),hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp d hdp hdk hdx htube w κ Z hZ hZc ξ hξ ν X v hX hx Zc
  have hp₀ : P₀≤p := (le_max_left _ _).trans hp
  have hp2 : 2≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hkp : 2≤k₀*p := by
    have hh := (div_le_iff₀ hk₀).mp
      ((le_max_right 2 (2/k₀)).trans ((le_max_right P₀ _).trans hp))
    simpa only [mul_comm] using hh
  have hpp : 1<p := by linarith
  have hqp : 1<(κ:ℝ)*p := by
    have hh := mul_le_mul_of_nonneg_right κ.property.1 (by linarith : 0≤p)
    linarith
  obtain ⟨B,Q,SU,SV,hB,hQ,hSU,hSV,hBG,he⟩ := hcoeff p hp₀ d hdp hdk hdx htube κ
  let γ := fun t:ℝ => (ξ:Fin N → Plane)+t • ν
  have hγ : ContDiffAt ℝ 1 γ 0 := by dsimp [γ]; fun_prop
  have hγ0 : γ 0=(ξ:Fin N → Plane) := by simp [γ]
  have hγI : ∀ᶠ t in 𝓝 (0:ℝ),γ t∈interior K := by
    exact hγ.continuousAt.eventually (by rw [hγ0]; exact isOpen_interior.mem_nhds hξ)
  have hBc : ContDiffAt ℝ 1 (fun t => B (γ t)) 0 := by
    have hh := hB.contDiffAt (isOpen_interior.mem_nhds hξ)
    rw [←hγ0] at hh
    exact hh.comp 0 hγ
  have hQc : ContDiffAt ℝ 1 (fun t => Q (γ t)) 0 := by
    have hh := hQ.contDiffAt (isOpen_interior.mem_nhds hξ)
    rw [←hγ0] at hh
    exact hh.comp 0 hγ
  have hSUc : ContDiffAt ℝ 1 (fun t => SU (γ t)) 0 := by
    have hh := hSU.contDiffAt (isOpen_interior.mem_nhds hξ)
    rw [←hγ0] at hh
    exact hh.comp 0 hγ
  have hSVc : ContDiffAt ℝ 1 (fun t => SV (γ t)) 0 := by
    have hh := hSV.contDiffAt (isOpen_interior.mem_nhds hξ)
    rw [←hγ0] at hh
    exact hh.comp 0 hγ
  have hZcc : ContDiffAt ℝ 1 Zc 0 := by
    have hh := hZc.contDiffAt (isOpen_interior.mem_nhds hξ)
    rw [←hγ0] at hh
    exact hh.comp 0 hγ
  have hzero : ∀ᶠ t in 𝓝 (0:ℝ),bcfAugmentedMap p (κ*p) hpp hqp G
      (closedIntegralCLM hΩ hb) (B (γ t)) (Q (γ t)) (B (γ t)+(Zc t).1,(Zc t).2)=0 := by
    filter_upwards [hγI] with t ht
    let β : K := ⟨γ t,interior_subset ht⟩
    have hh := actual_correction_augmented_zero (d (κ,β)) (w (κ,β)) G hG (Q β) ((he β).2.1)
    change bcfAugmentedMap p (κ*p) hpp hqp G (closedIntegralCLM hΩ hb)
      (B β) (Q β) (B β+(Z β).1,(Z β).2)=0
    rw [(he β).1,hZ β]
    simpa only [hdp,hdk] using hh
  have hUeq : (fun y => closedDatumExtension (Zc 0).1.1 y) =ᶠ[𝓝 (X 0)] (w (κ,ξ)).φ := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    dsimp [Zc]
    simp only [zero_smul,add_zero,hZ ξ,closedDatumExtension_apply _ y (subset_closure hy)]
    rfl
  have hVeq : (fun y => closedDatumExtension (Zc 0).1.2 y) =ᶠ[𝓝 (X 0)] (w (κ,ξ)).ψ := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    dsimp [Zc]
    simp only [zero_smul,add_zero,hZ ξ,closedDatumExtension_apply _ y (subset_closure hy)]
    rfl
  obtain ⟨hU,hV⟩ := actual_nonlinear_correction_interior_C2 hχ hnear (w (κ,ξ))
  exact augmented_correction_moving_gradients hΩ hb hgraph p (κ*p) hpp hqp G hG
    (closedIntegralCLM hΩ hb) (fun t => B (γ t)) (fun t => Q (γ t)) Zc
    (fun t => SU (γ t)) (fun t => SV (γ t)) hBc hQc hZcc hSUc hSVc
    (Filter.Eventually.of_forall (fun t => hBG (γ t))) hzero X v hX hx
    ((hU.contDiffAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq hUeq)
    ((hV.contDiffAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq hVeq)

end PlanarArxiv.Construction
