import CorrectionActualCircleC1
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import CorrectionCircleNeighborhood
import PaperCorrectionExteriorSharpPotential
import PaperCorrectionActualSharpEstimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open SharpInverse NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell
  Geometric Matching MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal sharp weak equation upgrades the already obtained value,
forcing and multiplier bounds to a uniform C1 bound on fixed open circle
neighbourhoods. Actual corrected coefficients are bounded internally. -/
theorem actual_sharp_circle_neighborhood_C1 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l t ρ H Cg Cr σ η M Cc Cu Cf Cd : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l t) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hη : 0 < η)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : Continuous χ)
    (hM : 0 < M) (hCc : 0 ≤ Cc) (hCu : 0 ≤ Cu) (hCf : 0 ≤ Cf) (hCd : 0 ≤ Cd) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K, P ≤ d.p →
      ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ), ∀ c₀ : Fin N × Fin 2 → ℝ,
      let ε := (Real.exp (-(d.p*concentrationRate d.κ)))^η
      ‖z‖ ≤ M*ε → (∑ j, |c₀ j|) ≤ Cc*ε/d.p →
      ∀ f g u v : E → ℝ, ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      Continuous u → Continuous v → ∀ c r : Fin N × Fin 2 → ℝ,
      d.SharpSolution z χ f g u v c r →
      d.forcingSize σ f g ≤ Cf*ε → (∑ j, |c j|) ≤ Cd*ε →
      (∀ x ∈ Ω, |u x|+|v x| ≤ Cu*d.p*ε) →
      ∀ i : Fin N, ∀ x : E, |‖x-d.ξ i‖-3*ρ| < ρ/8 →
      ContDiffAt ℝ 1 u x ∧ ContDiffAt ℝ 1 v x ∧
        |u x|+‖fderiv ℝ u x‖+|v x|+‖fderiv ℝ v x‖ ≤ C*d.p*ε := by
  obtain ⟨P,hP,hpot⟩ := actual_sharp_potentials_bounded_exterior
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hK hinside hσ hσ2 hη hχb hM hCc (r := 2*ρ) (by positivity)
  obtain ⟨CL,hCL,hlocal⟩ := weak_poisson_circle_neighborhood_C1 hρ
  let B : ℝ := 1+(N:ℝ)/(2*ρ)^2
  let D : ℝ := 1+Cu+(Cf+512*Cd)*B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨P,2*CL*D,hP,by positivity,?_⟩
  intro d hd z c₀ ε hz hc₀ f g u v hf hg hu hv c r hs hforcing hc hub i x hx
  have hε : 0 ≤ ε := Real.rpow_nonneg (Real.exp_pos _).le _
  have hp : 1 ≤ d.p := d.hp.le
  have hp0 : 0 ≤ d.p := zero_le_one.trans hp
  let δ : Fin N → ℝ := fun j => Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))
  let w := residualWeight σ δ d.ξ
  let Q := fun y => ∑ j, c j*d.testingWeight χ j y
  let F := fun y => d.sharpPotentialU z y*v y+(f y+Q y)
  let G := fun y => d.sharpPotentialV z y*u y+(g y+Q y)
  have hQ : ContinuousOn Q (closure Ω) := by
    apply continuousOn_finsetSum
    intro j _
    exact ((translationTestingWeight_continuous hχ _ _ _).const_mul (c j)).continuousOn
  have hFc : ContinuousOn F Ω :=
    (((d.sharpPotentialU_continuous z).mul hs.hv).add (hf.add hQ)).mono subset_closure
  have hGc : ContinuousOn G Ω :=
    (((d.sharpPotentialV_continuous z).mul hs.hu).add (hg.add hQ)).mono subset_closure
  have hsource (y:E) (hy:y∈Ω) (hfar:∀j,2*ρ ≤ ‖y-d.ξ j‖) :
      |F y|+|G y| ≤ D*d.p*ε := by
    have hpots := hpot d hd z c₀ hz hc₀ y (subset_closure hy) hfar
    have hpair := actual_linear_sources_weighted_bound hb hf hg hχb hσ2
      δ (fun _ => Real.exp_pos _) d.ξ c y hy
    change |f y+Q y|+|g y+Q y| ≤ (d.forcingSize σ f g+512*1*(∑j,|c j|))*w y at hpair
    have hw : w y ≤ B := residualWeight_exterior_bound hσ (by positivity)
      δ (fun _ => Real.exp_pos _) d.ξ hfar
    have hw0 : 0 ≤ w y := zero_le_one.trans
      (residualWeight_bounds σ δ d.ξ (fun _ => Real.exp_pos _) y).1
    have hrhs : |f y+Q y|+|g y+Q y| ≤ (Cf+512*Cd)*ε*B := by
      apply hpair.trans
      calc
        _ ≤ (Cf*ε+512*(Cd*ε))*w y := by
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hforcing,hc]) hw0
        _ ≤ (Cf*ε+512*(Cd*ε))*B := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = _ := by ring
    have hprod : |d.sharpPotentialU z y*v y|+|d.sharpPotentialV z y*u y| ≤ |u y|+|v y| := by
      rw [abs_mul,abs_mul]
      have ha : |d.sharpPotentialU z y| ≤ 1 := by linarith only [hpots,abs_nonneg (d.sharpPotentialV z y)]
      have hb' : |d.sharpPotentialV z y| ≤ 1 := by linarith only [hpots,abs_nonneg (d.sharpPotentialU z y)]
      nlinarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg (v y)),
        mul_le_mul_of_nonneg_right hb' (abs_nonneg (u y))]
    have hF := abs_add_le (d.sharpPotentialU z y*v y) (f y+Q y)
    have hG := abs_add_le (d.sharpPotentialV z y*u y) (g y+Q y)
    have hpe : ε ≤ d.p*ε := by nlinarith only [mul_le_mul_of_nonneg_right hp hε]
    have hscale := mul_le_mul_of_nonneg_left hpe (show 0 ≤ (Cf+512*Cd)*B by positivity)
    have hvalues := hub y hy
    change |F y|+|G y| ≤ _
    dsimp only [F,G,D]
    nlinarith only [hF,hG,hprod,hrhs,hvalues,hscale,mul_nonneg hp0 hε]
  have hvalues (y:E) (hy:y∈Ω) : |u y|+|v y| ≤ D*d.p*ε := by
    apply (hub y hy).trans
    have hle : Cu ≤ D := by
      dsimp [D]
      have ht : 0 ≤ (Cf+512*Cd)*B := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hp0) hε
  have hU := hlocal hΩ hb d.ξ (hinside d.ξ d.hξ) (hsep d.ξ d.hξ)
    u F hu hFc hs.hPu (D*d.p*ε) (by positivity)
    (fun y hy => (le_add_of_nonneg_right (abs_nonneg (v y))).trans (hvalues y hy))
    (fun y hy hfar => (le_add_of_nonneg_right (abs_nonneg (G y))).trans (hsource y hy hfar)) i x hx
  have hV := hlocal hΩ hb d.ξ (hinside d.ξ d.hξ) (hsep d.ξ d.hξ)
    v G hv hGc hs.hPv (D*d.p*ε) (by positivity)
    (fun y hy => (le_add_of_nonneg_left (abs_nonneg (u y))).trans (hvalues y hy))
    (fun y hy hfar => (le_add_of_nonneg_left (abs_nonneg (F y))).trans (hsource y hy hfar)) i x hx
  refine ⟨hU.1,hV.1,?_⟩
  nlinarith only [hU.2,hV.2]

end PlanarArxiv.Construction
