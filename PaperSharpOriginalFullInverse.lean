import PaperSharpActualPrescribedSolution
import PaperSharpActualHolderEquiv
import PaperSharpWeakUniqueness

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction NNReal

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.SharpInverse RadialPower.NonlinearFixedPoint
namespace PlanarArxiv.Construction

open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
open SharpSchauder DifferentialGeometry.Analysis.Schauder ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_sharp_full_inverse {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l t ρ H Cg Cr σ η M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l t) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 + σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4 * ρ)) (ball (ξ j) (4 * ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1)
    (hηm : η < m - 2) (hM : 0 < M)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1)
    (hcut : ∀ s, 3 * ρ ≤ s → χ s = 0) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K, P ≤ d.p →
      ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
      ‖z‖ ≤ M * (Real.exp (-(d.p * concentrationRate d.κ))) ^ η →
      ∀ {C₀ : ℝ} (a : ActualNonlinearCorrection d χ η C₀),
      EqOn (closedDatumExtension z.1) a.φ (closure Ω) →
      EqOn (closedDatumExtension z.2) a.ψ (closure Ω) →
      (
        ∀ f g : E → ℝ, ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
        ∀ r : Fin N × Fin 2 → ℝ,
        ∃ u v : E → ℝ, ∃ c : Fin N × Fin 2 → ℝ,
          d.SharpSolution z χ f g u v c r ∧
          DeGiorgi.MemH01 u Ω ∧ DeGiorgi.MemH01 v Ω ∧
          ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
          EqOn u (fun _ => 0) (frontier Ω) ∧
          EqOn v (fun _ => 0) (frontier Ω) ∧
          (∀ s : ℝ, 1 < s →
            DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              2 (ENNReal.ofReal s) u Ω ∧
            DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              2 (ENNReal.ofReal s) v Ω) ∧
          starGauge Ω (fun _ => 1) u + starGauge Ω (fun _ => 1) v ≤
            C * d.p * (d.forcingSize σ f g + ∑ j, |r j|) ∧
          (∑ j, |c j|) ≤ C * (d.forcingSize σ f g + ∑ j, |r j|) ∧
          ∀ u' v' c',
            IsH01Poisson Ω
              (fun x => d.sharpPotentialU z x*v' x+(f x+∑j,c' j*d.testingWeight χ j x)) u' →
            IsH01Poisson Ω
              (fun x => d.sharpPotentialV z x*u' x+(g x+∑j,c' j*d.testingWeight χ j x)) v' →
            (∀j,(∫x in Ω,d.testingWeight χ j x*(u' x+v' x))=r j) →
            u' =ᵐ[MeasureTheory.volume.restrict Ω] u ∧
            v' =ᵐ[MeasureTheory.volume.restrict Ω] v ∧ c'=c
      ) ∧
      (
        ∀ {α : ℝ≥0} (hα : 0 < α), α < 1 → α ≤ α₀ →
        ∃ aH bH : BoundedHolderSpace (X := closure Ω) (F := ℝ) α,
        ∃ qH : (Fin N × Fin 2) →
            BoundedHolderSpace (X := closure Ω) (F := ℝ) α,
          (∀ x : closure Ω, aH x = d.sharpPotentialU z x) ∧
          (∀ x : closure Ω, bH x = d.sharpPotentialV z x) ∧
          (∀ j (x : closure Ω), qH j x = d.testingWeight χ j x) ∧
          ∃ e : AugmentedC2ZeroHolder Ω α
                (finite_C2_uniqueDiffOn_closure hΩ hgraph)
                (Fin N × Fin 2) ≃L[ℝ]
                AugmentedHolderData Ω α (Fin N × Fin 2),
            ∀ t, e t = holderAugmentedForward hΩ hb
              (finite_C2_uniqueDiffOn_closure hΩ hgraph) hα aH bH qH t
      ) := by
  obtain ⟨P₀, C, hP₀, hC, hSol⟩ :=
    actual_sharp_prescribed_moment_solution
      hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
      hσ hσ2 hη hη1 hηm hM hχb hχ hnear hone hcut
  obtain ⟨P₁, _hP₁, hIso⟩ :=
    actual_sharp_prescribed_holder_equiv
      hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
      hσ hσ2 hη hη1 hηm hM hχb hχ hnear hone hcut
  let P : ℝ := max (max P₀ P₁) (max 3 (3 / k₀))
  have hP0 : P₀ ≤ P :=
    (le_max_left P₀ P₁).trans
      (le_max_left (max P₀ P₁) (max 3 (3 / k₀)))
  have hP1 : P₁ ≤ P :=
    (le_max_right P₀ P₁).trans
      (le_max_left (max P₀ P₁) (max 3 (3 / k₀)))
  refine ⟨P, C, hP₀.trans_le hP0, hC, ?_⟩
  intro d hd z hz C₀ a hzφ hzψ
  have hp3 : 3 ≤ d.p :=
    (le_max_left 3 (3 / k₀)).trans
      ((le_max_right (max P₀ P₁) (max 3 (3 / k₀))).trans hd)
  have hdiv : 3 / k₀ ≤ d.p :=
    (le_max_right 3 (3 / k₀)).trans
      ((le_max_right (max P₀ P₁) (max 3 (3 / k₀))).trans hd)
  have hkprod : 3 ≤ k₀ * d.p := by
    have ht : 3 ≤ d.p * k₀ := (div_le_iff₀ hk₀).mp hdiv
    nlinarith
  have hκprod : k₀ * d.p ≤ d.κ * d.p :=
    mul_le_mul_of_nonneg_right d.hκ.1 (by linarith : 0 ≤ d.p)
  have hp : 2 < d.p := by
    linarith
  have hq : 2 < d.κ * d.p := by
    linarith
  refine ⟨?_, ?_⟩
  · intro f g hf hg r
    obtain ⟨u,v,c,hs,hU,hV,hu,hv,hu0,hv0,hW,hn,hc,hUnique⟩ :=
      hSol d (hP0.trans hd) z hz f g hf hg r
    refine ⟨u,v,c,hs,hU,hV,hu,hv,hu0,hv0,hW,hn,hc,?_⟩
    intro u' v' c' hPu hPv hmom
    exact d.sharp_weak_unique_of_continuous_unique z
      (hχ.of_le (by norm_num)) hnear hf hg hUnique hPu hPv hmom
  · exact hIso d (hP1.trans hd) z hz a hzφ hzψ hp hq

end PlanarArxiv.Construction
