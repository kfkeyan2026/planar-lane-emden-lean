import PaperActualReducedFamilyData
import LinearActualAmplitudeLimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual scales and amplitudes belonging to the same nonlinear family
satisfy both exact prefactors, the uniform coarse scale law, and a genuine
common amplitude error tending to zero. No centers or new branch are chosen. -/
theorem actual_family_scale_amplitude_uniform {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg m η M Cc : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p : ℝ, P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
        let L := p*concentrationRate t.1+((a.d t).z i).1
        let δ := Real.exp (-L)
        let A := amplitudeU p ((t.1 : ℝ)*p) L
        let B := amplitudeV p ((t.1 : ℝ)*p) L
        0 < δ ∧ 0 < A ∧ 0 < B ∧
        δ^2*((t.1 : ℝ)*p)*B^p/A = 1 ∧
        δ^2*p*A^((t.1 : ℝ)*p)/B = 1 ∧
        |Real.log (1/δ)-p*concentrationRate t.1| ≤ H ∧
        |A-Real.exp (1/(1+(t.1 : ℝ)))|+
          |B-Real.exp ((t.1 : ℝ)/(1+(t.1 : ℝ)))| ≤ C*(1+Real.log p)/p := by
  obtain ⟨P,C,hP,hC,hrate⟩ := actual_amplitudes_uniform_log_rate hk₀ hk hH
  refine ⟨P,C,hP,hC,?_⟩
  intro p hp a t i L δ A B
  have hp1 : 1 < p := by simpa only [a.hdp] using (a.d t).hp
  have hq1 : 1 < (t.1 : ℝ)*p := by simpa only [a.hdp,a.hdk] using (a.d t).hq
  obtain ⟨hA,hB,hbalU,hbalV⟩ := actual_amplitude_balances hp1 hq1 L
  refine ⟨Real.exp_pos _,hA,hB,hbalU,hbalV,?_,?_⟩
  · dsimp only [δ,L]
    rw [one_div,Real.log_inv,Real.log_exp]
    simpa only [neg_neg,add_sub_cancel_left] using ((a.d t).hz i).1
  · exact (hrate p t.1 ((a.d t).z i).1 hp t.1.property ((a.d t).hz i).1).2.2

theorem actual_family_amplitudes_uniform_convergence {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg m η M Cc : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) :
    ∀ ε > 0, ∃ P : ℝ, 0 < P ∧ ∀ p : ℝ, P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
        let L := p*concentrationRate t.1+((a.d t).z i).1
        |amplitudeU p ((t.1 : ℝ)*p) L-Real.exp (1/(1+(t.1 : ℝ)))|+
          |amplitudeV p ((t.1 : ℝ)*p) L-Real.exp ((t.1 : ℝ)/(1+(t.1 : ℝ)))| < ε := by
  obtain ⟨P₀,C,hP₀,_hC,hbound⟩ := actual_family_scale_amplitude_uniform
    (ρ := ρ) (Cg := Cg) (m := m) (η := η) (M := M) (Cc := Cc) (χ := χ) (K := K)
    hΩ hb hgraph hk₀ hk hH
  have hlim : Tendsto (fun p : ℝ => C*(1+Real.log p)/p) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using logarithmic_error_scale_tendsto.const_mul C
  intro ε hε
  obtain ⟨P₁,hP₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp a t i
  exact ((hbound p ((le_max_left _ _).trans hp) a t i).2.2.2.2.2.2).trans_lt
    (hP₁ p ((le_max_right _ _).trans hp))

end PlanarArxiv.Construction
