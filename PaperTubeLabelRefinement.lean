import PaperTubeFamilyInjectivity
import PaperConstructedNondegeneratePositiveSolution
import PaperConstructionCorrectedExteriorValues

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
namespace PlanarArxiv.Construction
open RadialPower Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell TransportCorrection ReducedEquations
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform center positivity and exterior decay refine any prescribed
paper label neighborhood to every smaller fixed physical neighborhood.
No new center localization assumption is made. -/
theorem actual_equal_fields_refine_labels {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u σ η ρ H Cg Ccorr Cforce : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hη : 0 < η)
    {χ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hCcorr : 0 < Ccorr)
    {s : ℝ} (hs : 0 < s) :
    ∃P : ℝ,0 < P ∧ ∀p : ℝ,P ≤ p →
      ∀A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K,
      ∀κ : Icc k₀ k₁,∀ξ β : K,
      (∀i,‖β.val i-ξ.val i‖ ≤ ρ/2) →
      (A.a (κ,ξ)).correctedClosedPair=(A.a (κ,β)).correctedClosedPair →
      ∀i,‖β.val i-ξ.val i‖ ≤ s := by
  obtain ⟨PC,b,hPC,hbpos,hCenter⟩ := chosen_C1_family_center_V_positive
    (C:=Cforce) hk₀ hk hρ hH hCg hm hη hCcorr hinside
  let r := min s ρ
  have hr : 0 < r := lt_min hs hρ
  obtain ⟨PE,C,_hPE,hC,hExt⟩ := actual_corrected_exterior_value_source_bound
    (M:=Ccorr) (Cc:=Ccorr) hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH
    hK hinside hσ hσ2 hη hχb hCcorr hCcorr.le hr
  refine ⟨max PC (max PE (2*C/b)),hPC.trans_le (le_max_left _ _),?_⟩
  intro p hp A κ ξ β hcoarse heq i
  by_contra hn
  have hfarself : r ≤ ‖β.val i-ξ.val i‖ :=
    (min_le_left s ρ).trans (not_le.mp hn).le
  have hfar : ∀j,r ≤ ‖β.val i-ξ.val j‖ := by
    intro j
    by_cases hij : i=j
    · simpa only [←hij] using hfarself
    · by_contra hj
      have hi : β.val i∈ball (ξ.val i) (4*ρ) := by
        rw [mem_ball,dist_eq_norm]
        exact (hcoarse i).trans_lt (by linarith)
      have hj' : β.val i∈ball (ξ.val j) (4*ρ) := by
        rw [mem_ball,dist_eq_norm]
        exact (not_le.mp hj).trans ((min_le_right s ρ).trans_lt (by linarith))
      exact Set.disjoint_left.mp (hsep ξ ξ.property i j hij) hi hj'
  have hx : β.val i∈closure Ω := subset_closure
    (hinside β β.property i (mem_ball_self (by positivity)))
  have hnorm : ‖(A.a (κ,ξ)).closedPair‖ ≤
      Ccorr*(Real.exp (-((A.d (κ,ξ)).p*concentrationRate (A.d (κ,ξ)).κ)))^η := by
    apply le_trans _ (A.a (κ,ξ)).closedPair_sum_norm
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hext := hExt (A.d (κ,ξ))
    (by simpa only [A.hdp] using ((le_max_left _ _).trans ((le_max_right _ _).trans hp)))
    (A.a (κ,ξ)).closedPair (A.a (κ,ξ)).c hnorm (A.a (κ,ξ)).multiplierSmall
    (β.val i) hx (by simpa only [A.hdx] using hfar)
  dsimp only at hext
  rw [(A.a (κ,ξ)).closedPair_eq.1 hx,(A.a (κ,ξ)).closedPair_eq.2 hx,A.hdp] at hext
  have heqV := (correctedClosedPair_eq_fields (A.a (κ,ξ)) (A.a (κ,β)) heq).2 hx
  dsimp only at heqV
  have hc := hCenter p ((le_max_left _ _).trans hp) A (κ,β) i
  simp only [A.hdx] at hc
  have hvalue : b ≤ C/p := by
    have hh := le_abs_self ((A.d (κ,ξ)).sumV (β.val i)+(A.a (κ,ξ)).ψ (β.val i))
    have hc0 := hc
    rw [←heqV] at hc0
    linarith only [hc0,hh,hext,abs_nonneg ((A.d (κ,ξ)).sumU (β.val i)+(A.a (κ,ξ)).φ (β.val i)),
      abs_nonneg ((max ((A.d (κ,ξ)).sumV (β.val i)+(A.a (κ,ξ)).ψ (β.val i)) 0)^p+
        ∑j,(A.a (κ,ξ)).c j*(A.d (κ,ξ)).testingWeight χ j (β.val i)),
      abs_nonneg ((max ((A.d (κ,ξ)).sumU (β.val i)+(A.a (κ,ξ)).φ (β.val i)) 0)^((A.d (κ,ξ)).κ*p)+
        ∑j,(A.a (κ,ξ)).c j*(A.d (κ,ξ)).testingWeight χ j (β.val i))]
  have hp0 : 0 < p := hPC.trans_le ((le_max_left _ _).trans hp)
  have hbound : 2*C/b ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hc2 := (div_le_iff₀ hbpos).mp hbound
  have hcv := (le_div_iff₀ hp0).mp hvalue
  nlinarith

end PlanarArxiv.Construction
