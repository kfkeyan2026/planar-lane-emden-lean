import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualCorrectionGramError

import LinearPhysicalTailDecomposition



set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory Metric

open scoped Topology ContDiff

open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction

open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)



theorem scaled_exponential_power_reciprocal {p lam lam0 η : ℝ}

    (hp : 0 < p) (hlam0 : 0 < lam0) (hlam : lam0 ≤ lam) (hη : 0 < η) :

    p*(Real.exp (-(p*lam)))^η ≤ (1/(lam0*(η/2)))^2/p := by

  let ε := Real.exp (-(p*lam))

  have he : 0 < ε := Real.exp_pos _

  have hh := exponential_power_inverse_bound hp hlam0 hlam (half_pos hη)

  have hs : ε^η=ε^(η/2)*ε^(η/2) := by

    rw [←Real.rpow_add he]

    congr 1

    ring

  change p*ε^η ≤ _

  rw [hs]

  calc

    _ ≤ p*((1/(lam0*(η/2))/p)*(1/(lam0*(η/2))/p)) := by

      apply mul_le_mul_of_nonneg_left _ hp.le

      exact mul_self_le_mul_self (Real.rpow_nonneg he.le _) hh

    _ = _ := by field_simp



/-- The actual correction contributes a uniformly vanishing normalized

translation Gram error. This is an explicit O(1/p) bound, with no spatial

gradient smallness or center-parameter differentiation hypothesis. -/

theorem actual_correction_normalized_gram_error_uniform {N : ℕ} {Ω : Set E}

    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}

    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m η : ℝ}

    {K : Set (Fin N → E)} {χ : ℝ → ℝ}

    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ) (hη : 0 < η)

    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ r in 𝓝 (0:ℝ),χ r=1)

    (hB : ∀ s,|χ s| ≤ 1) (hcut : ∀ s,2*ρ ≤ s → χ s=0) :

    ∃ P A : ℝ,0 < P ∧ 0 < A ∧

      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →

      (∀ i,ball (d.ξ i) (4*ρ)⊆Ω) → ∀ C : ℝ,0 ≤ C →

      ∀ a : ActualNonlinearCorrection d χ η C,∀ i:Fin N,∀ l j:Fin 2,

      |(d.p*Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1)))*

        (∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*

          coordinatePartial (fun y => a.φ y+a.ψ y) j x)| ≤ A*C/d.p := by

  obtain ⟨P,A,hP,hA,herror⟩ := actual_correction_translation_error_uniform

    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (H:=H) (Cg:=Cg) (Cr:=Cr) (m:=m) (K:=K)

    hk₀ hk hρ hχ hnear hB hcut

  let lam0 : ℝ := k₀/(2*(1+k₁))

  have hlam0 : 0 < lam0 := by dsimp only [lam0]; have : 0 < k₁ := hk₀.trans_le hk; positivity

  let B : ℝ := (1/(lam0*(η/2)))^2

  have hBpos : 0 < B := by dsimp only [B]; positivity

  refine ⟨P,A*B,hP,mul_pos hA hBpos,?_⟩

  intro d hdp hinside C hC a i l j

  have hp : 0 < d.p := by linarith [d.hp]

  let δ := Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1))

  have hδ : 0 < δ := Real.exp_pos _

  have he := herror d hdp hinside η C hC a i l j

  have hexp := scaled_exponential_power_reciprocal hp hlam0

    (ProjectionCell.concentrationRate_compact_bounds hk₀ d.hκ).2.1 hη

  change d.p*(Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ)))^η ≤ B/d.p at hexp

  rw [abs_mul,abs_of_pos (mul_pos hp hδ)]

  calc

    _ ≤ (d.p*δ)*(A*C*(Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ)))^η/δ) :=

      mul_le_mul_of_nonneg_left he (mul_pos hp hδ).le

    _ = A*C*(d.p*(Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ)))^η) := by

      field_simp

    _ ≤ A*C*(B/d.p) := mul_le_mul_of_nonneg_left hexp (mul_nonneg hA.le hC)

    _ = _ := by ring



end PlanarArxiv.Construction

