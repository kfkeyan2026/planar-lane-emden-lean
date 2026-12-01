import PaperTubeUniqueRepresentation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
namespace PlanarArxiv.Construction
open RadialPower Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell TransportCorrection ReducedEquations TubeUniqueness
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Original arbitrary-configuration tubular uniqueness, with the actual
family and its force constructed before the nested label neighborhoods. -/
def OriginalTubeUniquenessFamily {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (k₀ k₁ m η : ℝ) (K Ks : Set (Fin N → E)) : Prop :=
  ∃ρ : ℝ, ∃χ : ℝ → ℝ, ∃H Cg P₀ Ccorr Cforce : ℝ,
    0 < ρ ∧ 0 ≤ H ∧ 0 < Cg ∧ 0 < P₀ ∧ 0 < Ccorr ∧ 0 < Cforce ∧
    ContDiff ℝ ∞ χ ∧ (∀s,χ s∈Icc (0 : ℝ) 1) ∧
    (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
    (∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
    (∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
    ∃A : (p : ℝ) → P₀ ≤ p →
      ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K,
    ∀O : Set (Fin N → E),IsOpen O → O⊆Ks →
      (∀ξ∈O,∀β∈O,∀i,‖β i-ξ i‖ ≤ ρ/2) →
      ∀K₀ : Set (Fin N → E),IsCompact K₀ → K₀⊆O →
      ∃P cstar : ℝ,P₀ ≤ P ∧ 0 < P ∧ 0 < cstar ∧
      ∀p (hp₀ : P₀ ≤ p),P ≤ p → ∀κ : Icc k₀ k₁,∀ξ₀ : K,
      (ξ₀ : Fin N → E)∈K₀ → ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      PositiveClassicalPair Ω p ((κ : ℝ)*p) z →
      ‖z.1-((A p hp₀).d (κ,ξ₀)).closedU‖+‖z.2-((A p hp₀).d (κ,ξ₀)).closedV‖ ≤ cstar/p^2 →
      ∃!ξ : {ξ : K | (ξ : Fin N → E)∈O},
        (A p hp₀).ambientForce κ ξ.val=0 ∧ z=((A p hp₀).a (κ,ξ.val)).correctedClosedPair

theorem original_tube_uniqueness_family_with_parameters {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {K Ks : Set (Fin N → E)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hsub : K⊆admissibleConfigurations N Ω) (hKs : IsCompact Ks) (hKssub : Ks⊆interior K) :
    OriginalTubeUniquenessFamily hΩ hb hg k₀ k₁ m η K Ks := by
  classical
  obtain ⟨ρ,hρ,hinside,hsep,χ,hχinf,hχ2,_hχcompact,hχ01,hχb,hχone,hnear,hχcut,_hχ3⟩ :=
    compact_configuration_original_cutoff hΩ hK hsub
  obtain ⟨ζ,hζ,hζabs,hone,hcut⟩ := exists_unique_zero_transport_cutoff hρ
  obtain ⟨H,Cg,P₀,Ccorr,Cforce,hH,hCg,hP₀,hCc,hCf,hFamily⟩ :=
    actual_C1_reduced_family_exists hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK
      hinside hsep hσ hσ2 hη hη1 hηm hχb hχ2 hnear hχone hχcut hζ hζabs hone hcut
  let A : (p : ℝ) → P₀ ≤ p →
      ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K :=
    fun p hp=>Classical.choice (hFamily p hp)
  have hUnique := actual_polynomial_tube_unique_representation
    (Cforce:=Cforce) hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le
    hK hConv hsub hKs hKssub hinside hsep hσ hσ2 hη hη1 hηm hχinf hnear hχ01 hχone hχcut hCc
  refine ⟨ρ,χ,H,Cg,P₀,Ccorr,Cforce,hρ,hH,hCg,hP₀,hCc,hCf,hχinf,hχ01,hχone,hχcut,
    hinside,hsep,A,?_⟩
  intro O hO hOKs hlabel K₀ hK₀ hK₀O
  obtain ⟨PU,cstar,_hPU,hcstar,hU⟩ := hUnique O hO hOKs hlabel K₀ hK₀ hK₀O
  refine ⟨max P₀ PU,cstar,le_max_left _ _,hP₀.trans_le (le_max_left _ _),hcstar,?_⟩
  intro p hp₀ hp κ ξ₀ hξ₀ z hz htube
  exact hU p ((le_max_right _ _).trans hp) (A p hp₀) κ ξ₀ hξ₀ z hz htube

/-- The main arbitrary-center clause of original Theorem 5.11. No
modulation, projected equation, or uniqueness assumption is added. -/
theorem theorem_5_11_tube {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K Ks : Set (Fin N → E)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hsub : K⊆admissibleConfigurations N Ω) (hKs : IsCompact Ks) (hKssub : Ks⊆interior K) :
    ∃m η : ℝ,2 < m ∧ 0 < η ∧ η < 1 ∧
      OriginalTubeUniquenessFamily hΩ hb (fun x hx=>(hholder x hx).to_C2) k₀ k₁ m η K Ks := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩ := construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,original_tube_uniqueness_family_with_parameters hΩ hb
    (fun x hx=>(hholder x hx).to_C2) hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm
    hK hConv hsub hKs hKssub⟩

end PlanarArxiv.Construction
