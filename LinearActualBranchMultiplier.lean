import LinearMatchedTestingIdentity
import LinearRadialCutoffGeometry
import LinearCutoffDiscrepancy
import ResidualComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace RadialPower.LinearInverse
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge

/-- The actual six-field projected Poisson specification, retained explicitly
in the branch theorem. -/
def ActualProjectionSpec {n : ℕ} {Ω : Set GramPlane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (ξ : Fin n → GramPlane) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → GramPlane → ℝ) : Prop :=
  ∀ i,
    IsH01Poisson Ω (fun x => (max (matchedCellV p κ hp hq ξ z i x) 0)^p)
      (matchedProjectionU hΩ hb hgraph p κ hp hq ξ z RU i) ∧
    IsH01Poisson Ω (fun x => (max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
      (matchedProjectionV hΩ hb hgraph p κ hp hq ξ z RV i) ∧
    ContDiffOn ℝ 2 (matchedProjectionU hΩ hb hgraph p κ hp hq ξ z RU i) (closure Ω) ∧
    ContDiffOn ℝ 2 (matchedProjectionV hΩ hb hgraph p κ hp hq ξ z RV i) (closure Ω) ∧
    EqOn (matchedProjectionU hΩ hb hgraph p κ hp hq ξ z RU i) (fun _ => 0) (frontier Ω) ∧
    EqOn (matchedProjectionV hΩ hb hgraph p κ hp hq ξ z RV i) (fun _ => 0) (frontier Ω)

/-- The actual constructed matching branch supplies every potential-error
input of the multiplier estimate. There is no assumed discrepancy integral,
Gram coercivity, commutator estimate or derivative bound on the unknowns.
This proves the multiplier part of Proposition3.3, not its inverse existence. -/
theorem actual_branch_multiplier_bound {n : ℕ} {Ω : Set GramPlane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l r ρ σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l r) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) {K : Set (Fin n → GramPlane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) (hρ : 0 < ρ)
    (hσ : 0 < σ) (hσ1 : σ < 1) (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2-σ)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hnear : ∀ᶠ q in 𝓝 (0:ℝ),χ q=1)
    (hχb : ∀ q,|χ q| ≤ 1) (hcut : ∀ q,3*ρ ≤ q → χ q=0) :
    ∃ (U : Set (Fin n → GramPlane)) (P C : ℝ),
      IsOpen U ∧ K ⊆ U ∧ 0 < P ∧ 0 < C ∧
      ∀ p κ : ℝ,P ≤ p → κ∈Icc k₀ k₁ → 2 < p ∧ 2 < κ*p ∧
      ∀ (hp : 1 < p) (hq : 1 < κ*p),
      ∃ z : (Fin n → GramPlane) → (Fin n → ℝ×ℝ),ContDiffOn ℝ 1 z U ∧
        (∀ ξ∈U,matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
            (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ‖ < 1) ∧
        ∀ ξ∈K,∃ RU RV : Fin n → GramPlane → ℝ,
          ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) RU RV ∧
          ∀ (u v h₁ h₂ : GramPlane → ℝ) (c : Fin n×Fin 2 → ℝ),
          IsH01Poisson Ω (fun x => projectedPotentialU hΩ hb hgraph p κ hp hq ξ (z ξ) RV x*v x+
            h₁ x+matchedMultiplierSource χ p κ ξ (z ξ) c x) u →
          IsH01Poisson Ω (fun x => projectedPotentialV hΩ hb hgraph p κ hp hq ξ (z ξ) RU x*u x+
            h₂ x+matchedMultiplierSource χ p κ ξ (z ξ) c x) v →
          ContinuousOn h₁ (closure Ω) → ContinuousOn h₂ (closure Ω) →
          ∀ M : ℝ,0 ≤ M → (∀ x∈Ω,|u x|+|v x| ≤ M) →
            (∑ i,|c i|) ≤ C*(starGauge Ω
                (residualWeight σ (fun i => Real.exp (-(p*concentrationRate κ+(z ξ i).1))) ξ) h₁+
              starGauge Ω (residualWeight σ (fun i => Real.exp (-(p*concentrationRate κ+(z ξ i).1))) ξ) h₂+
              (Real.exp (-(p*concentrationRate κ)))^η*M) := by
  obtain ⟨U,P₀,C₀,T,Q,hU,hKU,hP₀,hC₀,_hT,_hQ,hRes⟩ :=
    actual_full_residual_and_potential_bounds hΩ hb hgraph hJ hk₀ hk hm hK hsub hρ
      hσ hσ1 hη hη1 hηm hinside hsep
  obtain ⟨L,hL,hlead⟩ := canonical_leading_configuration_bound (k₁:=k₁)
    hΩ hb hgraph hk₀ hK hsub
  have hE : 0 ≤ L+1 := by linarith
  obtain ⟨P₁,C,hP₁,hC,hMain⟩ := uniform_multiplier_from_potential_integrals (n:=n)
    hΩ hb hJ hk₀ hk hm hE hσ hη1.le hC₀.le hχ hnear hχb hcut
  refine ⟨U,max P₀ P₁,C,hU,hKU,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp2,hq2,hres⟩ := hRes p κ ((le_max_left _ _).trans hpP) hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq
  obtain ⟨z,hzC,hz,hloc⟩ := hres hp hq
  refine ⟨z,hzC,hz,?_⟩
  intro ξ hξ
  obtain ⟨RU,RV,hspec,hr⟩ := hloc ξ hξ
  have hzbound : ‖z ξ‖ ≤ L+1 :=
    (norm_le_norm_sub_add (z ξ) (leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ)).trans
      (by linarith [(hz ξ (hKU hξ)).2,hlead κ hκ ξ hξ])
  have hzi (i : Fin n) : |(z ξ i).1| ≤ L+1 ∧ |(z ξ i).2| ≤ L+1 := by
    have hn := (norm_le_pi_norm (z ξ) i).trans hzbound
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le (z ξ i)).trans hn,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le (z ξ i)).trans hn⟩
  have hclosed (i : Fin n) : closedBall (ξ i) (3*ρ) ⊆ Ω := by
    intro x hx
    apply hinside ξ hξ i
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
  have hball (i : Fin n) : ball (ξ i) (3*ρ) ⊆ Ω := ball_subset_closedBall.trans (hclosed i)
  have hdis : Pairwise (fun i j => Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))) := by
    intro i j hij
    exact (hsep ξ hξ i j hij).mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))
  have hcg := fun i => actual_radial_cutoff_geometry hχ hnear hcut (ξ i) (hclosed i)
  have hpot (i : Fin n) :
      let a := matchedProfile p κ (z ξ i).2 hp hq
      let Lp := p*concentrationRate κ+(z ξ i).1
      let F := fun x => |χ ‖x-ξ i‖| *
        (|physicalPotentialDifferenceU a Lp (ξ i)
          (projectedPotentialV hΩ hb hgraph p κ hp hq ξ (z ξ) RU) x|+
        |physicalPotentialDifferenceV a Lp (ξ i)
          (projectedPotentialU hΩ hb hgraph p κ hp hq ξ (z ξ) RV) x|)
      IntegrableOn F Ω ∧ (∫ x in Ω,F x) ≤ C₀*(Real.exp (-(p*concentrationRate κ)))^η := by
    have hi := hr.2.2.2.2.1 i
    have hc : Continuous (fun x : GramPlane => χ ‖x-ξ i‖) := by fun_prop
    have hzero (x : GramPlane) (hx : x∉ball (ξ i) (3*ρ)) : χ ‖x-ξ i‖=0 := by
      apply hcut
      simpa only [mem_ball,dist_eq_norm,not_lt] using hx
    obtain ⟨hint,hbound⟩ := cutoff_core_integral_bound (Ω:=Ω) measurableSet_ball hi.1
      (fun x _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hc
      (fun x => hχb ‖x-ξ i‖) hzero
    dsimp only
    simp_rw [matched_physical_potential_discrepancy]
    refine ⟨hint,hbound.trans ?_⟩
    simpa only [one_mul] using hi.2
  refine ⟨RU,RV,hspec,?_⟩
  intro u v h₁ h₂ c hu hv hh₁ hh₂ M hM huv
  exact hMain p κ ((le_max_right _ _).trans hpP) hκ hp2 hq2
    (fun i => (z ξ i).2) (fun i => (z ξ i).1)
    (fun i => (hzi i).2) (fun i => (hzi i).1)
    (fun i => matchedProfile p κ (z ξ i).2 hp hq) ξ hball hdis
    (fun i => (hcg i).2.2.1) (fun i => (hcg i).2.2.2)
    _ _ u v h₁ h₂ c hu hv hh₁ hh₂ hpot M hM huv

end RadialPower.LinearInverse
