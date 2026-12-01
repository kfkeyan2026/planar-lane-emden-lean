import PaperCoreLogBackground
import LinearCoreLogComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.LinearInverse RadialPower.ProjectionCell
open RadialPower.ProjectedLinear RadialPower.Residual
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The three core estimates hold for every actual background at the same
uniform threshold. In particular, changing to a linear-data wrapper does not
change the projected potentials or require choosing new projections. -/
theorem uniform_background_core_log_estimates {N : ℕ} {Ω : Set E}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u σ B : ℝ} {K : Set (Fin N→E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    (hσ : 0 < σ)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (3*ρ) ⊆ Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ : ℝ→ℝ} (hχ : Continuous χ) (hχb : ∀ r,|χ r| ≤ B) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧
      ∀ d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → CoreLogarithmicEstimates Ω ρ m σ d.p
        (Real.exp (-(d.p*concentrationRate d.κ))) C χ d.cellScale d.ξ
        (fun x => d.potentialU x+d.potentialV x) := by
  obtain ⟨P,Ct,hP,hCt,htail⟩ := uniform_actual_core_log_tail (N:=N)
    ho hb hg hJ hk₀ hk hm hρ hH hCg hCr
  obtain ⟨Cf,hCf,hforce⟩ := actual_core_forcing_log_bound (N:=N) hb hρ hH hσ
  obtain ⟨Cq,hCq,hweight⟩ := translationTestingWeight_log_integrable_bound hχ hχb
  let C := Ct+Cf+Cq
  have hC : 0 < C := by dsimp [C]; positivity
  have htC : Ct ≤ C := by dsimp [C]; linarith
  have hfC : Cf ≤ C := by dsimp [C]; linarith
  have hqC : Cq ≤ C := by dsimp [C]; linarith
  refine ⟨P,C,hP,hC,?_⟩
  intro d hp
  have ht (i : Fin N) := htail d.p d.κ hp d.hκ d.hp d.hq d.ξ d.z d.hz
    d.RU d.RV d.hspec d.hmatch i (hinside d.ξ d.hξ i) (d.herr i) (d.hrem i)
  refine ⟨fun i => (ht i).1,?_,?_,?_⟩
  · intro i R hR
    apply ((ht i).2 R hR).trans
    have hpow : 0 ≤ R^(2-m) := Real.rpow_nonneg (by linarith) _
    have hl : 0 ≤ 1+Real.log R := by
      linarith [Real.log_nonneg (show 1 ≤ R by linarith)]
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htC hpow) hl
    have hex : 0 ≤ C*d.p*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2) :=
      mul_nonneg (mul_nonneg hC.le (by linarith [d.hp]))
        (Real.rpow_nonneg (Real.exp_pos _).le _)
    linarith
  · intro i f hf
    obtain ⟨hI,hbound⟩ := hforce d.p d.κ (by linarith [d.hp])
      (hk₀.trans_le d.hκ.1) (fun j => (d.z j).1) (fun j => (d.hz j).1)
      d.ξ (hsep d.ξ d.hξ) i (hinside d.ξ d.hξ i) f hf
    refine ⟨hI,hbound.trans ?_⟩
    have hT := (continuous_datum_starGauge hb hf (fun x _ =>
      (residualWeight_bounds σ d.cellScale d.ξ (fun j => d.cellScale_pos j) x).1)).2.1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfC (by linarith [d.hp])) hT
  · intro i j
    have hh := hweight (d.cellScale i) (d.cellScale_pos i) (d.ξ i) j
    exact ⟨hh.1.integrableOn,(hh.2.2 (3*ρ)).trans hqC⟩

end PlanarArxiv.Construction
