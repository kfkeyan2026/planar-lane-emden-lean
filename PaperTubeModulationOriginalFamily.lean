import PaperTubeModulationActualConclusion
import PaperUniqueReducedZeroFamilyAPI
import UniqueReducedZeroTransportCutoff
import LinearOriginalRadialCutoff
import ConstructionParameterSelection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
namespace PlanarArxiv.Construction
open RadialPower Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell TransportCorrection ReducedEquations
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same family exists over every compact convex configuration set.
Every compact inner set admits literal modulation with the manuscript sum
norm and a fixed positive scaled uniqueness ball. No critical-point or
nondegeneracy assumption is made. -/
def OriginalModulationFamily {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (k₀ k₁ m η : ℝ) (K : Set (Fin N → E)) : Prop :=
  ∃ρ : ℝ, ∃χ : ℝ → ℝ, ∃H Cg P₀ Ccorr Cforce : ℝ,
    0 < ρ ∧ 0 ≤ H ∧ 0 < Cg ∧ 0 < P₀ ∧ 0 < Ccorr ∧ 0 < Cforce ∧
    ContDiff ℝ ∞ χ ∧ (∀s,χ s∈Icc (0 : ℝ) 1) ∧
    (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
    (∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
    (∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
    ∃A : (p : ℝ) → P₀ ≤ p →
      ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K,
    ∀K₀ : Set (Fin N → E),IsCompact K₀ → K₀⊆interior K →
    ∃P C r₀ r₁ : ℝ,P₀ ≤ P ∧ 0 < P ∧ 0 < C ∧ 0 < r₀ ∧ 0 < r₁ ∧
    ∀p (hp₀ : P₀ ≤ p),P ≤ p → ∀κ : Icc k₀ k₁,∀ξ₀ : K,
      (ξ₀ : Fin N → E)∈K₀ →
      ActualBackgroundModulationSumAt (fun ξ=>(A p hp₀).d (κ,ξ)) χ p κ C r₀ r₁ ξ₀

theorem original_modulation_family_with_parameters {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {K : Set (Fin N → E)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hsub : K⊆admissibleConfigurations N Ω) :
    OriginalModulationFamily hΩ hb hg k₀ k₁ m η K := by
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
  refine ⟨ρ,χ,H,Cg,P₀,Ccorr,Cforce,hρ,hH,hCg,hP₀,hCc,hCf,hχinf,hχ01,hχone,hχcut,
    hinside,hsep,A,?_⟩
  intro K₀ hK₀ hK₀sub
  obtain ⟨PM,C,r₀,r₁,_hPM,hC,hr₀,hr₁,hMod⟩ := actual_background_modulation_sum
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le hCg.le
    hK hConv hsub hK₀ hK₀sub hinside hsep hσ hσ2 hη hη1 hηm
    (hχinf.of_le (by norm_num)) hnear hχ01 hχcut hζ.continuous hζabs hone hcut
  refine ⟨max P₀ PM,C,r₀,r₁,le_max_left _ _,hP₀.trans_le (le_max_left _ _),hC,hr₀,hr₁,?_⟩
  intro p hp₀ hp κ ξ₀ hξ₀
  exact hMod p ((le_max_right _ _).trans hp) (A p hp₀).d (A p hp₀).hdp
    (A p hp₀).hdk (A p hp₀).hdx (fun t=>((A p hp₀).htube t).le) κ ξ₀ hξ₀

/-- Original Lemma 5.10 on an arbitrary compact convex configuration
neighborhood. Matching and weight parameters are selected internally. -/
theorem lemma_5_10 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin N → E)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hsub : K⊆admissibleConfigurations N Ω) :
    ∃m η : ℝ,2 < m ∧ 0 < η ∧ η < 1 ∧
      OriginalModulationFamily hΩ hb (fun x hx=>(hholder x hx).to_C2) k₀ k₁ m η K := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩ := construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,original_modulation_family_with_parameters hΩ hb
    (fun x hx=>(hholder x hx).to_C2) hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm
    hK hConv hsub⟩

end PlanarArxiv.Construction
