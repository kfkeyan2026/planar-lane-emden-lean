import PaperActualContinuousAllW2Bounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory Function RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction ENNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace ActualLinearBackground
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}

/-- The original projected equation and all individual-solution conclusions
of the uniform inverse proposition, with the actual common multiplier. -/
def InverseConclusion (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ→ℝ) (σ η C : ℝ) (f g u v : E→ℝ) (c : Fin N×Fin 2→ℝ) : Prop :=
  d.Solution χ f g u v c ∧ DeGiorgi.MemH01 u Ω ∧ DeGiorgi.MemH01 v Ω ∧
  ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
  EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧
  (∀ r : ℝ,1<r →
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal r) u Ω ∧
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal r) v Ω) ∧
  starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤ C*d.p*d.forcingSize σ f g ∧
  (∑ j,|c j|)≤C*(d.forcingSize σ f g+(Real.exp (-(d.p*concentrationRate d.κ)))^η*
    (starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v)) ∧
  ∀ u' v' c',d.Solution χ f g u' v' c' →
    EqOn u' u (closure Ω) ∧ EqOn v' v (closure Ω) ∧ c'=c

end ActualLinearBackground

/-- The conclusions hold for every actual solution, so they also apply to
the identical operator chosen in the parameter-continuity construction. -/
theorem actual_solution_all_conclusions {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm : η < m-2)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P≤d.p → ∀ f g u v c,ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      d.Solution χ f g u v c → d.InverseConclusion χ σ η C f g u v c := by
  obtain ⟨P,C,hP,hC,hall⟩ := actual_continuous_solution_with_W2_all_bounds hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨P,C,hP,hC,?_⟩
  intro d hdp f g u v c hf hg hs
  obtain ⟨S,hS⟩ := hall d hdp
  obtain ⟨_hs0,hu1,hv1,huz,hvz,hn,hcoef,_hreg,hunique⟩ := hS f g hf hg
  obtain ⟨heU,heV,hec⟩ := hunique u v c hs
  have heUg := starGauge_eq_of_eqOn (heU.mono subset_closure) (w:=fun _=>1)
  have heVg := starGauge_eq_of_eqOn (heV.mono subset_closure) (w:=fun _=>1)
  refine ⟨hs,hs.hPu.1,hs.hPv.1,hu1.congr (fun x hx=>heU hx),
    hv1.congr (fun x hx=>heV hx),?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (heU (frontier_subset_closure hx)).trans (huz hx)
  · intro x hx
    exact (heV (frontier_subset_closure hx)).trans (hvz hx)
  · intro s hs'
    exact d.solution_memWkp_all_exponents (hχ.of_le (by norm_num)) hnear hf hg hs hs'
  · rwa [heUg,heVg]
  · rwa [heUg,heVg,hec]
  · intro u' v' c' hs'
    obtain ⟨heU',heV',hec'⟩ := hunique u' v' c' hs'
    exact ⟨heU'.trans heU.symm,heV'.trans heV.symm,hec'.trans hec.symm⟩

end PlanarArxiv.Construction
