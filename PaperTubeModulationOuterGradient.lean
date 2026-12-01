import TubeModulationGramEquiv
import PaperReducedActualOuterSumC1
import PaperConstructionGreenCompactBounds
import ConstructionFiniteCoefficientJets
import ResidualExteriorCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual approximate background has a uniform O(1/p) ordinary
spatial gradient away from all centers. The Green jets, finite masses,
amplitudes and the true projected remainder are all supplied internally. -/
theorem actual_background_outer_gradient {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) (hr : 0 < r) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀x∈Ω,(∀i,r ≤ ‖x-d.ξ i‖) →
      ContDiffAt ℝ 1 d.sumU x ∧ ContDiffAt ℝ 1 d.sumV x ∧
      ‖fderiv ℝ d.sumU x‖+‖fderiv ℝ d.sumV x‖ ≤ C/d.p := by
  obtain ⟨P₁,D,hP₁,hD,herror⟩ := uniform_actual_projected_sum_outer_C1
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hinside hr
  obtain ⟨P₂,A,hP₂,hA,hcoef⟩ := uniform_matched_outer_coefficients hJ hk₀ hk hH
  let T : Set E := ⋃i : Fin N,(fun ξ : Fin N → E => ξ i) '' K
  have hT : IsCompact T := isCompact_iUnion fun i=>hK.image (continuous_apply i)
  have hTΩ : T⊆Ω := by
    intro x hx
    obtain ⟨i,ξ,hξ,rfl⟩ := mem_iUnion.mp hx
    exact hinside ξ hξ i (mem_ball_self (by positivity))
  obtain ⟨B,hB,hgreen⟩ := (canonicalGreen_closed_compact_jets hΩ hb hg hholder hα₀ hα₀1 hT hTΩ hr).1
  refine ⟨max P₁ P₂,D+(N:ℝ)*A*B,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro d hp x hx hfar
  have hp0 : 0 < d.p := zero_lt_one.trans d.hp
  have hnh : closure Ω∈𝓝 x := mem_of_superset (hΩ.mem_nhds hx) subset_closure
  let AU := fun i=>2*Real.pi*amplitudeU d.p (d.κ*d.p)
    (d.p*concentrationRate d.κ+(d.z i).1)*
    massA (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/(d.κ*d.p)
  let AV := fun i=>2*Real.pi*amplitudeV d.p (d.κ*d.p)
    (d.p*concentrationRate d.κ+(d.z i).1)*
    massB (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/d.p
  let G := fun i (y : E)=>canonicalGreen hΩ hb hg (y,d.ξ i)
  let f := fun y=>∑i,AU i*G i y
  let g := fun y=>∑i,AV i*G i y
  let eU := fun y=>d.sumU y-f y
  let eV := fun y=>d.sumV y-g y
  have he := herror d ((le_max_left _ _).trans hp) x hx hfar
  change ContDiffAt ℝ 1 eU x ∧ ContDiffAt ℝ 1 eV x ∧
    ∀j : ℕ,j ≤ 1 → ‖iteratedFDeriv ℝ j eU x‖+‖iteratedFDeriv ℝ j eV x‖ ≤
      D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p at he
  have hj i := hgreen (d.ξ i) (mem_iUnion.mpr ⟨i,d.ξ,d.hξ,rfl⟩)
    x (subset_closure hx) (hfar i)
  have huniq := PlanarArxiv.BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hg
  have hf := finite_coefficient_within_jet_bound huniq (subset_closure hx) AU G
    (fun i=>(hj i).1) (fun i j hj'=>(hj i).2 j hj')
  have hv := finite_coefficient_within_jet_bound huniq (subset_closure hx) AV G
    (fun i=>(hj i).1) (fun i j hj'=>(hj i).2 j hj')
  have hfc : ContDiffAt ℝ 1 f x := hf.1.contDiffAt hnh
  have hgc : ContDiffAt ℝ 1 g x := hv.1.contDiffAt hnh
  have hfb : ‖fderiv ℝ f x‖ ≤ (∑i,|AU i|)*B := by
    simpa only [norm_iteratedFDerivWithin_one _ (huniq x (subset_closure hx)),
      fderivWithin_of_mem_nhds hnh] using hf.2 1 (by norm_num)
  have hgb : ‖fderiv ℝ g x‖ ≤ (∑i,|AV i|)*B := by
    simpa only [norm_iteratedFDerivWithin_one _ (huniq x (subset_closure hx)),
      fderivWithin_of_mem_nhds hnh] using hv.2 1 (by norm_num)
  have hcoeff i : |AU i|+|AV i| ≤ A/d.p :=
    (hcoef d.p d.κ ((le_max_right _ _).trans hp) d.hκ).2.2 d.hp d.hq
      (d.z i).1 (d.z i).2 (d.hz i).1 (d.hz i).2
  have hsum : (∑i,|AU i|)+(∑i,|AV i|) ≤ (N:ℝ)*(A/d.p) := by
    rw [←Finset.sum_add_distrib]
    exact (Finset.sum_le_sum (fun i _=>hcoeff i)).trans_eq (by simp)
  have hrest : ‖fderiv ℝ eU x‖+‖fderiv ℝ eV x‖ ≤ D/d.p := by
    have hh := he.2.2 1 (by norm_num)
    simp only [norm_iteratedFDeriv_one] at hh
    exact hh.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hD.le
        (concentration_error_factor_le_one hp0 (hk₀.trans_le d.hκ.1) (sub_pos.mpr hm).le)) hp0.le)
  have hU : d.sumU=(fun y=>eU y+f y) := by funext y; dsimp only [eU]; ring
  have hV : d.sumV=(fun y=>eV y+g y) := by funext y; dsimp only [eV]; ring
  rw [hU,hV]
  refine ⟨he.1.add hfc,he.2.1.add hgc,?_⟩
  rw [fderiv_fun_add (he.1.differentiableAt (by norm_num)) (hfc.differentiableAt (by norm_num)),
    fderiv_fun_add (he.2.1.differentiableAt (by norm_num)) (hgc.differentiableAt (by norm_num))]
  have hs := mul_le_mul_of_nonneg_right hsum hB.le
  have ht := add_le_add (norm_add_le (fderiv ℝ eU x) (fderiv ℝ f x))
    (norm_add_le (fderiv ℝ eV x) (fderiv ℝ g x))
  have heq : (D+(N:ℝ)*A*B)/d.p=D/d.p+((N:ℝ)*(A/d.p))*B := by ring
  rw [heq]
  nlinarith

end PlanarArxiv.Construction
