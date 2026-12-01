import RefinedActualNormalization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open Matching Matching.C1Algebra MatchingGreen ProjectionCell Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual first-jet coefficient data for the refined reduced map. All
functions here are the literal finite-p matched coefficients. -/
structure RefinedCoefficientControl {n : ℕ} (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (R : Plane→ℝ) (G : Plane→Plane→ℝ)
    (z : (Fin n→Plane)→Fin n→ℝ×ℝ) (ξ : Fin n→Plane) (C b : ℝ) : Prop where
  smooth_alpha : ∀i,ContDiffAt ℝ 1 (fun β=>exactOuterAlpha p κ (z β i).1 (z β i).2 hp hq) ξ
  smooth_beta : ∀i,ContDiffAt ℝ 1 (fun β=>exactOuterBeta p κ (z β i).1 (z β i).2 hp hq) ξ
  positive_alpha : ∀i,b≤exactOuterAlpha p κ (z ξ i).1 (z ξ i).2 hp hq
  positive_beta : ∀i,b≤exactOuterBeta p κ (z ξ i).1 (z ξ i).2 hp hq
  values : ∀i,|exactOuterAlpha p κ (z ξ i).1 (z ξ i).2 hp hq|+
    |exactOuterBeta p κ (z ξ i).1 (z ξ i).2 hp hq|≤C
  derivatives : ∀i,‖fderiv ℝ (fun β=>exactOuterAlpha p κ (z β i).1 (z β i).2 hp hq) ξ‖+
    ‖fderiv ℝ (fun β=>exactOuterBeta p κ (z β i).1 (z β i).2 hp hq) ξ‖≤C/p
  inverse_smooth : ∀i,ContDiffAt ℝ 1 (fun β=>(exactOuterAlpha p κ (z β i).1 (z β i).2 hp hq*
    exactOuterBeta p κ (z β i).1 (z β i).2 hp hq)⁻¹) ξ
  inverse_bound : ∀i,BoundAt (fun β=>(exactOuterAlpha p κ (z β i).1 (z β i).2 hp hq*
    exactOuterBeta p κ (z β i).1 (z β i).2 hp hq)⁻¹) ξ C
  alpha_ratios : ∀i j,BoundAt (fun β=>exactOuterAlpha p κ (z β j).1 (z β j).2 hp hq /
    exactOuterAlpha p κ (z β i).1 (z β i).2 hp hq-1-
    4*Real.pi/(κ*p)*(configurationPhi R G β j-configurationPhi R G β i)) ξ (C/p^2)
  beta_ratios : ∀i j,BoundAt (fun β=>exactOuterBeta p κ (z β j).1 (z β j).2 hp hq /
    exactOuterBeta p κ (z β i).1 (z β i).2 hp hq-1-
    4*Real.pi/p*(configurationPhi R G β j-configurationPhi R G β i)) ξ (C/p^2)

/-- A single actual canonical matching family supplies every refined
coefficient estimate on an open neighborhood of the original compact
configuration set, with constants chosen before p and kappa. -/
theorem actual_refined_matching_coefficient_family {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁)
    {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations n Ω) :
    let R:=canonicalRobin hΩ hb hgraph
    let G:=fun x q=>canonicalGreen hΩ hb hgraph (x,q)
    ∃U : Set (Fin n→Plane),∃P C b:ℝ,
      IsOpen U ∧ K⊆U ∧ IsCompact (closure U) ∧ closure U⊆admissibleConfigurations n Ω ∧
      1<P ∧ 0<C ∧ 0<b ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→
      ∃hp:1<p,∃hq:1<κ*p,∃z:(Fin n→Plane)→Fin n→ℝ×ℝ,
      ContDiffOn ℝ 1 z U ∧ ∀ξ∈U,
        ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
        (∀y:Fin n→ℝ×ℝ,‖y-leadingConfiguration κ R G ξ‖≤1→
          matchingSystem p κ R G ξ y=0→y=z ξ) ∧
        RefinedCoefficientControl p κ hp hq R G z ξ C b := by
  dsimp only
  obtain ⟨U,hU,hKU,hUc,hUa⟩ := compact_configuration_neighborhood hΩ hK hsub
  obtain ⟨V,P₀,C₀,hV,hUV,_hVa,_hP₀,_hC₀,hmatching⟩ :=
    actual_full_matching hΩ hb hgraph hk₀ hk hUc hUa
  obtain ⟨P₁,B,b,hP₁,hB,hbpos,hreg⟩ :=
    uniform_actual_exact_coefficient_regular_bounds hΩ hb hgraph hJ hk₀ hk hUc hUa
  obtain ⟨P₂,D,_hP₂,hD,hder⟩ :=
    uniform_actual_exact_coefficient_derivative hΩ hb hgraph hJ hk₀ hk hUc hUa
  obtain ⟨P₃,A,_hP₃,hA,hrat⟩ :=
    uniform_actual_exact_coefficient_ratio_expansion hΩ hb hgraph hJ hk₀ hk hUc hUa
  obtain ⟨P₄,I,_hP₄,hI,hinv⟩ :=
    uniform_actual_exact_normalization hΩ hb hgraph hJ hk₀ hk hUc hUa
  let C:=B+D+A+I
  have hCB : B≤C := by dsimp [C]; linarith
  have hCD : D≤C := by dsimp [C]; linarith
  have hCA : A≤C := by dsimp [C]; linarith
  have hCI : I≤C := by dsimp [C]; linarith
  refine ⟨U,max P₁ (max P₀ (max P₂ (max P₃ P₄))),C,b,hU,hKU,hUc,hUa,
    hP₁.trans_le (le_max_left _ _),by dsimp [C]; positivity,hbpos,?_⟩
  intro p κ hpP hκ
  have hp₁ : P₁≤p := (le_max_left _ _).trans hpP
  have hp₀ : P₀≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₂ : P₂≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hp₃ : P₃≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  have hp₄ : P₄≤p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  obtain ⟨hp,hq,z,hzC,hz⟩ := hmatching p κ hp₀ hκ
  refine ⟨hp,hq,z,hzC.mono (fun ξ hξ=>hUV (subset_closure hξ)),?_⟩
  intro ξ hξ
  have hξc : ξ∈closure U := subset_closure hξ
  have hξv := hUV hξc
  have hnear : ∀ᶠβ in 𝓝 ξ,
      ‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β)=0 := by
    filter_upwards [hV.mem_nhds hξv] with β hβ
    exact ⟨(hz β hβ).2.2.1.le,(hz β hβ).2.2.2.1⟩
  have hr := hreg p κ hp₁ hκ hp hq z ξ hξc hnear
  have hd := hder p κ hp₂ hκ hp hq z ξ hξc hnear
  have hi := hinv p κ hp₄ hκ hp hq z ξ hξc hnear
  have he := hrat p κ hp₃ hκ hp hq z ξ hξc hnear
  refine ⟨(hz ξ hξv).2.2.1,(hz ξ hξv).2.2.2.1,(hz ξ hξv).2.2.2.2.2,?_⟩
  exact {
    smooth_alpha := fun i=>(hr i).1
    smooth_beta := fun i=>(hr i).2.1
    positive_alpha := fun i=>(hr i).2.2.1
    positive_beta := fun i=>(hr i).2.2.2.1
    values := fun i=>(hr i).2.2.2.2.trans hCB
    derivatives := fun i=>(hd i).trans (div_le_div_of_nonneg_right hCD (zero_lt_one.trans hp).le)
    inverse_smooth := fun i=>(hi i).2.1
    inverse_bound := fun i=>((hi i).2.2).mono hCI
    alpha_ratios := fun i j=>((he i j).1).mono (div_le_div_of_nonneg_right hCA (sq_nonneg p))
    beta_ratios := fun i j=>((he i j).2).mono (div_le_div_of_nonneg_right hCA (sq_nonneg p)) }

end RadialPower.ReducedEquations
