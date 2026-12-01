import PaperConstructionCanonicalOuterRate
import PaperConstructionGreenConfigurationContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual outer limit of one fixed selected family, including boundary
points. Uniform convergence on every positive-distance exterior region is
stronger than the manuscript's C1loc on closure Omega minus the peaks. -/
structure SelectedOuterLimit {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K) (ξstar : Fin N → E) : Prop where
  outer_C1 : ∀ r > 0, ∀ ε > 0, ∃ Q : ℝ, P ≤ Q ∧ ∀ p hp, Q ≤ p → ∀ κ : Icc k₀ k₁,
    let eU := fun x : E => p*(A p hp).correctedU (κ,Ξ p hp κ) x-
      ∑ i,canonicalOuterCoefficientU κ*canonicalGreen hΩ hb hgraph (x,ξstar i)
    let eV := fun x : E => p*(A p hp).correctedV (κ,Ξ p hp κ) x-
      ∑ i,canonicalOuterCoefficientV κ*canonicalGreen hΩ hb hgraph (x,ξstar i)
    ∀ x ∈ closure Ω, (∀ i, r ≤ ‖x-ξstar i‖) →
      ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
      ∀ n : ℕ, n ≤ 1 → ‖iteratedFDerivWithin ℝ n eU (closure Ω) x‖+
        ‖iteratedFDerivWithin ℝ n eV (closure Ω) x‖ < ε

theorem actual_selected_outer_limit {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η M Cc P : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) (hM : 0 < M) (hCc : 0 ≤ Cc)
    (A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K) {ξstar : Fin N → E} (hstar : ξstar ∈ K)
    (hconv : ∀ δ > 0, ∃ Q : ℝ, P ≤ Q ∧ ∀ p hp, Q ≤ p → ∀ κ,
      ‖(Ξ p hp κ : Fin N → E)-ξstar‖ < δ) : SelectedOuterLimit A Ξ ξstar := by
  constructor
  intro r hr ε hε
  obtain ⟨P₁,C,_hP₁,_hC,hactual⟩ := actual_family_canonical_outer_closed_rate
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc (show 0 < r/2 by positivity)
  have hlim : Tendsto (fun p : ℝ => C*(1+Real.log p)/p) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using logarithmic_error_scale_tendsto.const_mul C
  obtain ⟨P₂,hP₂⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))
  obtain ⟨δ,hδ,hmove⟩ := canonical_green_configuration_closed_continuity hΩ hb hgraph hholder hα₀ hα₀1 hK
    (fun ξ hξ i => hinside ξ hξ i (mem_ball_self (by positivity))) hk₀ hk
    (show 0 < r/2 by positivity) (ε/2) (by positivity)
  obtain ⟨P₃,_hP₃,hcenter⟩ := hconv (min δ (r/2)) (by positivity)
  let Q := max P (max P₁ (max P₂ P₃))
  refine ⟨Q,le_max_left _ _,?_⟩
  intro p hp hpp κ eU eV x hx hfar
  have hp₁ : P₁ ≤ p := (le_max_left P₁ _).trans ((le_max_right P _).trans hpp)
  have hp₂ : P₂ ≤ p := (le_max_left P₂ P₃).trans ((le_max_right P₁ _).trans ((le_max_right P _).trans hpp))
  have hp₃ : P₃ ≤ p := (le_max_right P₂ P₃).trans ((le_max_right P₁ _).trans ((le_max_right P _).trans hpp))
  let a := A p hp
  let t : Icc k₀ k₁ × K := (κ,Ξ p hp κ)
  let ξ : Fin N → E := Ξ p hp κ
  have hclose : ‖ξ-ξstar‖ < min δ (r/2) := hcenter p hp hp₃ κ
  have hfarcurrent i : r/2 ≤ ‖x-ξ i‖ := by
    have hi : ‖ξ i-ξstar i‖ < r/2 :=
      (norm_le_pi_norm (ξ-ξstar) i).trans_lt (hclose.trans_le (min_le_right _ _))
    have ht : ‖x-ξstar i‖ ≤ ‖x-ξ i‖+‖ξ i-ξstar i‖ := by
      calc
        _ = ‖(x-ξ i)+(ξ i-ξstar i)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith [hfar i]
  have hfarstar i : r/2 ≤ ‖x-ξstar i‖ := (by linarith : r/2 ≤ r).trans (hfar i)
  let f := fun y : E => p*a.correctedU t y-∑ i,canonicalOuterCoefficientU κ*canonicalGreen hΩ hb hgraph (y,ξ i)
  let g := fun y : E => p*a.correctedV t y-∑ i,canonicalOuterCoefficientV κ*canonicalGreen hΩ hb hgraph (y,ξ i)
  let u := fun y : E => ∑ i,canonicalOuterCoefficientU κ*
    (canonicalGreen hΩ hb hgraph (y,ξ i)-canonicalGreen hΩ hb hgraph (y,ξstar i))
  let v := fun y : E => ∑ i,canonicalOuterCoefficientV κ*
    (canonicalGreen hΩ hb hgraph (y,ξ i)-canonicalGreen hΩ hb hgraph (y,ξstar i))
  have hdist i : r/2 ≤ ‖x-(a.d t).ξ i‖ := by simpa only [a.hdx] using hfarcurrent i
  have hh := hactual p hp₁ a t x hx hdist
  simp only [a.hdx] at hh
  change ContDiffWithinAt ℝ 1 f (closure Ω) x ∧ ContDiffWithinAt ℝ 1 g (closure Ω) x ∧
    ∀ n : ℕ, n ≤ 1 → ‖iteratedFDerivWithin ℝ n f (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ n g (closure Ω) x‖ ≤ C*(1+Real.log p)/p at hh
  have hmoving := hmove ξ (Ξ p hp κ).property ξstar hstar
    (hclose.trans_le (min_le_left _ _)) κ κ.property x hx hfarcurrent hfarstar
  change ContDiffWithinAt ℝ 1 u (closure Ω) x ∧ ContDiffWithinAt ℝ 1 v (closure Ω) x ∧
    ∀ n : ℕ, n ≤ 1 → ‖iteratedFDerivWithin ℝ n u (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ n v (closure Ω) x‖ < ε/2 at hmoving
  have heU : eU = fun y => f y+u y := by
    funext y
    simp only [eU,f,u,mul_sub,Finset.sum_sub_distrib,a,t]
    ring
  have heV : eV = fun y => g y+v y := by
    funext y
    simp only [eV,g,v,mul_sub,Finset.sum_sub_distrib,a,t]
    ring
  rw [heU,heV]
  refine ⟨hh.1.add hmoving.1,hh.2.1.add hmoving.2.1,?_⟩
  intro n hn
  have hn' : (n : ℕ∞ω) ≤ 1 := by exact_mod_cast hn
  have huniq := finite_C2_uniqueDiffOn_closure hΩ hgraph
  rw [fun_iteratedFDerivWithin_add_apply (hh.1.of_le hn') (hmoving.1.of_le hn') huniq hx,
    fun_iteratedFDerivWithin_add_apply (hh.2.1.of_le hn') (hmoving.2.1.of_le hn') huniq hx]
  have h1 := norm_add_le (iteratedFDerivWithin ℝ n f (closure Ω) x) (iteratedFDerivWithin ℝ n u (closure Ω) x)
  have h2 := norm_add_le (iteratedFDerivWithin ℝ n g (closure Ω) x) (iteratedFDerivWithin ℝ n v (closure Ω) x)
  have h3 := hh.2.2 n hn
  have h4 := hmoving.2.2 n hn
  have h5 := hP₂ p hp₂
  linarith

end PlanarArxiv.Construction
