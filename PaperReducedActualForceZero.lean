import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedForceGramCoordinates
import ReducedTwoMatrixKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- On the same actual matching branch, the actual nonlinear force vanishes
exactly when its two original multipliers vanish. The uniform threshold is
derived from the canonical negative Gram gap and the actual four-entry limit. -/
theorem actual_nonlinear_force_zero_iff_uniform {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m η C : ℝ}
    {K : Set (Fin N → E)}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) (hρ : 0 < ρ)
    (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hm : 2 < m) (hη : 0 < η) (hC : 0 ≤ C)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hχ01 : ∀ s,χ s∈Icc (0:ℝ) 1) (hcut : ∀ s,2*ρ ≤ s → χ s=0) :
    ∃ P : ℝ,0 < P ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      (∀ i,ball (d.ξ i) (4*ρ)⊆Ω) →
      (∀ i j,i≠j → Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ))) →
      ∀ a : ActualNonlinearCorrection d χ η C,∀ i:Fin N,
      (nonlinearForce d.p (d.κ*d.p) (fun x => d.sumU x+a.φ x)
        (fun x => d.sumV x+a.ψ x) (d.ξ i) (3*ρ)=0 ↔ ∀ l:Fin 2,a.c (i,l)=0) := by
  obtain ⟨c,hc,hgap⟩ := canonicalTranslationGram_compact_gap
    (K:=Icc k₀ k₁) isCompact_Icc (fun κ hκ => hk₀.trans_le hκ.1)
  obtain ⟨P,hP,hgram⟩ := actual_nonlinear_gram_uniform_entries
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (K:=K)
    hk₀ hk hH hρ hCg hCr hm hη hC hχ hnear hχ01 hcut
    (show 0 < c/4 by positivity)
  refine ⟨P,hP,?_⟩
  intro d hdp hinside hsep a i
  constructor
  · intro hforce
    apply two_by_two_negative_scalar_kernel hc (hgap d.κ d.hκ)
      (show 0 ≤ c/4 by positivity) (show 2*(c/4) < c by linarith)
      (actualNonlinearTranslationGram d χ a i) (hgram d hdp hinside a i)
      (fun l => a.c (i,l))
    intro j
    have hf := actual_force_normalized_coordinate hρ hχ hnear hcut hinside hsep a i j
    rw [hforce] at hf
    simpa only [PiLp.zero_apply,mul_zero,zero_eq_neg] using hf
  · intro hz
    rw [actual_nonlinear_force_multiplier hρ hχ hnear hcut hinside hsep a i]
    simp only [hz,zero_smul,Finset.sum_const_zero,neg_zero]

end PlanarArxiv.Construction
