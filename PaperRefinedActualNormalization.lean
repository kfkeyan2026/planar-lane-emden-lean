import RefinedActualNormalization
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedActualCoefficientFirstJet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.Matching.C1Algebra RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A positive lower bound controls the genuine first jet of the inverse. -/
theorem boundAt_inv_of_positive_lower {g : X → ℝ} {x : X} {A b : ℝ}
    (hg : BoundAt g x A) (hb : 0<b) (hlower : b≤g x) :
    BoundAt (fun y => (g y)⁻¹) x ((1+A/b)/b) := by
  have hh := boundAt_const_mul (1/b) hg
  have hs : 1≤(1/b)*g x := by
    have hd : 1≤g x/b := (le_div_iff₀ hb).mpr (by simpa only [one_mul] using hlower)
    convert hd using 1
    ring
  have hi := boundAt_inv_of_one_le hh.1 hs hh.2.2
  have hfinal := boundAt_const_mul (1/b) hi
  have hid : (fun y => (1/b)*((1/b)*g y)⁻¹) = fun y => (g y)⁻¹ := by
    funext y
    simp only [mul_inv_rev,one_div,inv_inv]
    rw [mul_left_comm,inv_mul_cancel₀ hb.ne',mul_one]
  rw [hid] at hfinal
  simp only [abs_of_pos (one_div_pos.mpr hb)] at hfinal
  convert hfinal using 1
  ring

end PlanarArxiv.Construction

namespace PlanarArxiv.Construction
open Matching Matching.C1Algebra MatchingGreen ProjectionCell Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The exact alpha_i beta_i normalization is a genuine C1 multiplier
with a common bounded first jet. Its nonvanishing and all coefficient
derivatives are derived from the same actual matching branch. -/
theorem uniform_actual_exact_normalization {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧
      ∀ p κ : ℝ, P ≤ p → κ∈Icc k₀ k₁ → ∀ hp : 1<p, ∀ hq : 1<κ*p,
      ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ∈K,
      (∀ᶠ β in 𝓝 ξ, ‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖ ≤ 1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β) = 0) → ∀ i,
      let a := fun β => exactOuterAlpha p κ (z β i).1 (z β i).2 hp hq
      let b := fun β => exactOuterBeta p κ (z β i).1 (z β i).2 hp hq
      0<a ξ*b ξ ∧ ContDiffAt ℝ 1 (fun β => (a β*b β)⁻¹) ξ ∧
        BoundAt (fun β => (a β*b β)⁻¹) ξ C := by
  obtain ⟨P₁,B,b,hP₁,hB,hbpos,hreg⟩ :=
    uniform_actual_exact_coefficient_regular_bounds hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₂,D,_hP₂,hD,hder⟩ :=
    uniform_actual_exact_coefficient_derivative hΩ hb hgraph hJ hk₀ hk hK hsub
  let C := (1+(2*(B+D)*(B+D))/(b*b))/(b*b)
  refine ⟨max P₁ P₂,C,hP₁.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hnear i a c
  obtain ⟨ha,hc,hal,hcl,hval⟩ := hreg p κ ((le_max_left _ _).trans hpP) hκ hp hq z ξ hξ hnear i
  have hd := hder p κ ((le_max_right _ _).trans hpP) hκ hp hq z ξ hξ hnear i
  have hDa : ‖fderiv ℝ a ξ‖≤D :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hd).trans (div_le_self hD.le hp.le)
  have hDc : ‖fderiv ℝ c ξ‖≤D :=
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hd).trans (div_le_self hD.le hp.le)
  have haB : BoundAt a ξ (B+D) := ⟨ha.differentiableAt (by norm_num),
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hval).trans (le_add_of_nonneg_right hD.le),
    hDa.trans (le_add_of_nonneg_left hB.le)⟩
  have hcB : BoundAt c ξ (B+D) := ⟨hc.differentiableAt (by norm_num),
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hval).trans (le_add_of_nonneg_right hD.le),
    hDc.trans (le_add_of_nonneg_left hB.le)⟩
  have hprod : b*b≤a ξ*c ξ := mul_le_mul hal hcl hbpos.le (hbpos.trans_le hal).le
  have hpos : 0<a ξ*c ξ := (mul_pos hbpos hbpos).trans_le hprod
  refine ⟨hpos,(ha.mul hc).inv hpos.ne',?_⟩
  exact boundAt_inv_of_positive_lower (boundAt_mul haB hcB) (mul_pos hbpos hbpos) hprod

end PlanarArxiv.Construction
