import PaperCoreLogEstimates
import PaperCoreLogDataEstimates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.LinearInverse RadialPower.Matching RadialPower.ProjectionCell
open scoped Topology BigOperators NNReal
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Original-assumption construction of the very same backgrounds used by
the core logarithmic estimates and by actual_core_log_moment_of_local_L1.
No projection, local potential bound or logarithmic moment is supplied as
an input. The original compact ratio and shooting intervals are retained. -/
theorem lemma_4_5_backgrounds {N : ℕ} {Ω : Set E}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {α : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0 < α) (hα1 : α < 1)
    {k₀ k₁ m l u ρ σ B : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) {K : Set (Fin N→E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ : ℝ→ℝ} (hχ : Continuous χ) (hχb : ∀ r,|χ r| ≤ B) :
    let hg := fun x hx => (hholder x hx).to_C2
    ∃ (U : Set (Fin N→E)) (P C H Cg : ℝ),
      IsOpen U ∧ K ⊆ U ∧ 0 < P ∧ 0 < C ∧ 0 ≤ H ∧ 0 < Cg ∧
      ∀ p κ : ℝ,P ≤ p → κ∈Icc k₀ k₁ → 2 < p ∧ 2 < κ*p ∧
      ∃ z : (Fin N→E) → Fin N→ℝ×ℝ,ContDiffOn ℝ 1 z U ∧
        (∀ ξ∈U,matchingSystem p κ (canonicalRobin ho hb hg)
          (fun x y => canonicalGreen ho hb hg (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin ho hb hg)
            (fun x y => canonicalGreen ho hb hg (x,y)) ξ‖ < 1) ∧
        ∀ ξ∈K,∃ d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cg m K,
          d.p=p ∧ d.κ=κ ∧ d.ξ=ξ ∧ d.z=z ξ ∧
          CoreLogarithmicEstimates Ω ρ m σ d.p
            (Real.exp (-(d.p*concentrationRate d.κ))) C χ d.cellScale d.ξ
            (fun x => d.potentialU x+d.potentialV x) := by
  dsimp only
  let hg := fun x hx => (hholder x hx).to_C2
  obtain ⟨U,P,C,H,Cg,hU,hKU,hP,hC,hH,hCg,hmain⟩ := core_logarithmic_integrability
    ho hb hg hholder hα hα1 hJ hk₀ hk hm hK hsub hρ hσ hinside hsep hχ hχb
  refine ⟨U,P,C,H,Cg,hU,hKU,hP,hC,hH,hCg,?_⟩
  intro p κ hp hκ
  obtain ⟨hp2,hq2,hdata⟩ := hmain p κ hp hκ
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < κ*p := by linarith
  obtain ⟨z,hzC,hz,hproj⟩ := hdata hp1 hq1
  refine ⟨hp2,hq2,z,hzC,hz,?_⟩
  intro ξ hξ
  obtain ⟨RU,RV,hspec,hzb,herr,hrem,hlog⟩ := hproj ξ hξ
  let d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cg m K :=
    { p := p, κ := κ, hκ := hκ, hp := hp1, hq := hq1,
      ξ := ξ, hξ := hξ, z := z ξ, RU := RU, RV := RV,
      hz := hzb, hspec := hspec, hmatch := (hz ξ (hKU hξ)).1,
      herr := herr, hrem := hrem }
  exact ⟨d,rfl,rfl,rfl,rfl,hlog⟩

end PlanarArxiv.Construction
