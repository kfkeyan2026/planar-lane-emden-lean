import LinearCoreLogComplete
import PaperCoreLogTail
import PaperGeometricComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.LinearInverse
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open ProjectionCell ProjectedLinear Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine construction of the same matching branch and projections,
with one common threshold and constant for all three core estimates.
No projection, geometric-error or potential-bound premise is added. -/
theorem core_logarithmic_integrability {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0 < α) (hα1 : α < 1)
    {k₀ k₁ m l u ρ σ B:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) (hρ:0<ρ) (hσ:0<σ)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ:ℝ→ℝ} (hχ:Continuous χ) (hχb:∀r,|χ r|≤B) :
    ∃(U:Set (Fin N→E)) (P C H Cg:ℝ),IsOpen U ∧ K⊆U ∧ 0<P ∧ 0<C ∧ 0≤H ∧ 0<Cg ∧
      ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→2<p ∧ 2<κ*p ∧
      ∀hp:1<p,∀hq:1<κ*p,
      ∃z:(Fin N→E)→Fin N→ℝ×ℝ,ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U,matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
            (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ‖<1) ∧
        ∀ξ∈K,∃RU RV:Fin N→E→ℝ,
          ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) RU RV ∧
          (∀i,|(z ξ i).1|≤H ∧ |(z ξ i).2|≤H) ∧
          (∀i x,x∈ball (ξ i) (3*ρ)→|actualErrorU hΩ hb hgraph p κ ξ (z ξ) i x|+
            |actualErrorV hΩ hb hgraph p κ ξ (z ξ) i x|≤Cg*‖x-ξ i‖) ∧
          (∀i x,x∈ball (ξ i) (3*ρ)→|localRemainderU hΩ hb hgraph p κ hp hq ξ (z ξ) RU i x|+
            |localRemainderV hΩ hb hgraph p κ hp hq ξ (z ξ) RV i x|≤
              Cg*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
          CoreLogarithmicEstimates Ω ρ m σ p (Real.exp (-(p*concentrationRate κ))) C χ
            (fun i=>Real.exp (-(p*concentrationRate κ+(z ξ i).1))) ξ
            (fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ (z ξ) RV x+
              projectedPotentialV hΩ hb hgraph p κ hp hq ξ (z ξ) RU x) := by
  obtain ⟨U,P₀,Cg,hU,hKU,hP₀,hCg,hmain⟩ := actual_full_local_geometric_errors
    hΩ hb hgraph hholder hα hα1 hJ hk₀ hk hm hK hsub hρ hinside hsep
  obtain ⟨L,hL,hlead⟩ := canonical_leading_configuration_bound (k₁:=k₁)
    hΩ hb hgraph hk₀ hK hsub
  let H := L+1
  have hH : 0 ≤ H := by dsimp [H]; linarith
  obtain ⟨Pt,Ct,hPt,hCt,htail⟩:=uniform_actual_core_log_tail (N:=N) hΩ hb hgraph hJ hk₀ hk hm
    hρ hH hCg.le hCg.le
  obtain ⟨Cf,hCf,hforce⟩:=actual_core_forcing_log_bound (N:=N) hb hρ hH hσ
  obtain ⟨Cq,hCq,hweight⟩:=translationTestingWeight_log_integrable_bound hχ hχb
  let C:=Ct+Cf+Cq
  have hC:0<C := by dsimp [C]; positivity
  have htC:Ct≤C := by dsimp [C]; linarith
  have hfC:Cf≤C := by dsimp [C]; linarith
  have hqC:Cq≤C := by dsimp [C]; linarith
  refine ⟨U,max P₀ Pt,C,H,Cg,hU,hKU,hP₀.trans_le (le_max_left _ _),hC,hH,hCg,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp2,hq2,hdata⟩:=hmain p κ ((le_max_left _ _).trans hpP) hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq
  obtain ⟨z,hzC,hz,hproj⟩:=hdata hp hq
  refine ⟨z,hzC,hz,?_⟩
  intro ξ hξ
  obtain ⟨RU,RV,hspec,hgeometry⟩ := hproj ξ hξ
  have hzbound : ‖z ξ‖ ≤ H :=
    (norm_le_norm_sub_add (z ξ) (leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ)).trans
      (by dsimp [H]; linarith [(hz ξ (hKU hξ)).2,hlead κ hκ ξ hξ])
  have hzb (i : Fin N) : |(z ξ i).1| ≤ H ∧ |(z ξ i).2| ≤ H := by
    have hn := (norm_le_pi_norm (z ξ) i).trans hzbound
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le (z ξ i)).trans hn,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le (z ξ i)).trans hn⟩
  have herr : ∀i x,x∈ball (ξ i) (3*ρ) →
      |actualErrorU hΩ hb hgraph p κ ξ (z ξ) i x|+
        |actualErrorV hΩ hb hgraph p κ ξ (z ξ) i x| ≤ Cg*‖x-ξ i‖ :=
    fun i x hx => ((hgeometry i).2.2 x hx).2.2.1
  have hrem : ∀i x,x∈ball (ξ i) (3*ρ) →
      |localRemainderU hΩ hb hgraph p κ hp hq ξ (z ξ) RU i x|+
        |localRemainderV hΩ hb hgraph p κ hp hq ξ (z ξ) RV i x| ≤
          Cg*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p :=
    fun i x hx => ((hgeometry i).2.2 x hx).2.2.2.2.2.2
  have hins (i:Fin N):ball (ξ i) (3*ρ)⊆Ω :=
    (ball_subset_ball (by linarith)).trans (hinside ξ hξ i)
  have ht (i:Fin N):=htail p κ ((le_max_right _ _).trans hpP) hκ hp hq ξ (z ξ) hzb RU RV hspec
    (hz ξ (hKU hξ)).1 i (hins i) (herr i) (hrem i)
  refine ⟨RU,RV,hspec,hzb,herr,hrem,⟨fun i=>(ht i).1,?_,?_,?_⟩⟩
  · intro i R hR
    apply ((ht i).2 R hR).trans
    have hpow:0≤R^(2-m) := Real.rpow_nonneg (by linarith) _
    have hl:0≤1+Real.log R := by linarith [Real.log_nonneg (show 1≤R by linarith)]
    have hle:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htC hpow) hl
    have hex:0≤C*p*(Real.exp (-(p*concentrationRate κ)))^(m-2) := by
      exact mul_nonneg (mul_nonneg hC.le (by linarith)) (Real.rpow_nonneg (Real.exp_pos _).le _)
    linarith
  · intro i f hf
    obtain ⟨hI,hbound⟩:=hforce p κ (by linarith) (hk₀.trans_le hκ.1)
      (fun j=>(z ξ j).1) (fun j=>(hzb j).1) ξ (hsep ξ hξ) i (hins i) f hf
    refine ⟨hI,hbound.trans ?_⟩
    have hT:= (continuous_datum_starGauge hb hf (fun x _=>
      (residualWeight_bounds σ (fun j=>Real.exp (-(p*concentrationRate κ+(z ξ j).1))) ξ
        (fun _=>Real.exp_pos _) x).1)).2.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfC (by linarith)) hT
  · intro i j
    have hh:=hweight (Real.exp (-(p*concentrationRate κ+(z ξ i).1))) (Real.exp_pos _) (ξ i) j
    exact ⟨hh.1.integrableOn,(hh.2.2 (3*ρ)).trans hqC⟩

end PlanarArxiv.Construction
