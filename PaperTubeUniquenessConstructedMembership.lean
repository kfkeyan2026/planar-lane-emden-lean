import PaperConstructedNondegeneratePositiveSolution
import PaperTubeFamilyFields
import TubeUniquenessArchonCenterNeighborhood

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeUniqueness
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell ProjectionWeak TransportCorrection ReducedEquations Residual
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same selected center and corrected pair belong to every prescribed
neighborhood tube for large p. Positivity and the classical Dirichlet PDE
are derived from the actual zero multiplier, not assumed. -/
theorem chosen_family_constructed_tube_membership {N : ℕ} [NeZero N] {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    (hconn : IsPreconnected Ω)
    {k₀ k₁ ρ H Cg m η Ccorr Cforce D : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hCg : 0 ≤ Cg) (hm : 2 < m) (hη : 0 < η) (hCc : 0 < Ccorr) (hD : 0 ≤ D)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (ξstar : Fin N → E) (O₀ : Set (Fin N → E)) (hO₀ : O₀∈𝓝 ξstar) :
    ∃P : ℝ,0 < P ∧ ∀p : ℝ,P ≤ p →
      ∀A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K,
      ∀κ : Icc k₀ k₁,∀ξ : K,
      (∀j,(A.a (κ,ξ)).c j=0) → ‖(ξ : Fin N → E)-ξstar‖ ≤ D*Real.log p/p →
      let U := fun x=>(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x
      let V := fun x=>(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x
      let z := ((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV)+(A.a (κ,ξ)).closedPair
      (ξ : Fin N → E)∈O₀ ∧
      (∀x : closure Ω,z.1 x=U x ∧ z.2 x=V x) ∧
      ContDiffOn ℝ 2 U Ω ∧ ContDiffOn ℝ 2 V Ω ∧
      ContDiffOn ℝ 1 U (closure Ω) ∧ ContDiffOn ℝ 1 V (closure Ω) ∧
      EqOn U (fun _=>0) (frontier Ω) ∧ EqOn V (fun _=>0) (frontier Ω) ∧
      (∀x∈Ω,0 < U x ∧ 0 < V x) ∧
      (∀x∈Ω,-Laplacian.laplacian U x=(V x)^p ∧
        -Laplacian.laplacian V x=(U x)^((κ : ℝ)*p)) ∧
      ‖z.1-(A.d (κ,ξ)).closedU‖+‖z.2-(A.d (κ,ξ)).closedV‖ ≤
        Ccorr*(Real.exp (-(p*concentrationRate κ)))^η := by
  obtain ⟨PP,hPP,hPos⟩ := chosen_C1_family_zero_multiplier_positive (C:=Cforce)
    hconn hk₀ hk hρ hH hCg hm hη hCc hinside hχ hnear
  obtain ⟨PN,_hPN,hN⟩ := Archon.log_rate_eventually_in_neighborhood ξstar O₀ hO₀ D hD
  refine ⟨max PP PN,hPP.trans_le (le_max_left _ _),?_⟩
  intro p hp A κ ξ hc hrate U V z
  obtain ⟨hU2,hV2,hpos,_hnon,hU0,hV0,_hPU,_hPV,he⟩ :=
    hPos p ((le_max_left _ _).trans hp) A (κ,ξ) hc
  refine ⟨hN p ((le_max_right _ _).trans hp) ξ hrate,?_,hU2,hV2,
    (A.a (κ,ξ)).correctedU_C1,(A.a (κ,ξ)).correctedV_C1,hU0,hV0,hpos,he,?_⟩
  · intro x
    exact ⟨rfl,rfl⟩
  · have hh := (A.a (κ,ξ)).closedPair_sum_norm
    rw [A.hdp,A.hdk] at hh
    change ‖(A.d (κ,ξ)).closedU+(A.a (κ,ξ)).closedPair.1-(A.d (κ,ξ)).closedU‖+
      ‖(A.d (κ,ξ)).closedV+(A.a (κ,ξ)).closedPair.2-(A.d (κ,ξ)).closedV‖ ≤ _
    simpa only [add_sub_cancel_left] using hh

end PlanarArxiv.Construction
