import ResidualProjectionPositiveActual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace RadialPower.Residual
open ProjectionWeak ProjectionCell Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Actual finite-sum Laplacian linearity from genuine local C2 regularity. -/
theorem laplacian_finite_sum_at {ι : Type*} (S : Finset ι) (f : ι → V → ℝ) (x : V)
    (hf : ∀ i ∈ S, ContDiffAt ℝ 2 (f i) x) :
    Laplacian.laplacian (fun y => ∑ i ∈ S,f i y) x = ∑ i ∈ S,Laplacian.laplacian (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,laplacian_const,Pi.zero_apply]
  | @insert i S hi ih =>
    have hiC := hf i (Finset.mem_insert_self i S)
    have hSC : ∀ j ∈ S,ContDiffAt ℝ 2 (f j) x := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    change Laplacian.laplacian (f i+(fun y => ∑ j ∈ S,f j y)) x = _
    rw [hiC.laplacian_add (ContDiffAt.sum hSC),ih hSC]

/-- Finite classical representatives of genuine variational Poisson
solutions have the actual sum of their sources as their pointwise forcing. -/
theorem classical_weak_poisson_sum {n : ℕ} {Ω : Set V} (hΩ : IsOpen Ω)
    (f P : Fin n → V → ℝ) (hf : ∀ i,ContinuousOn (f i) Ω)
    (hP : ∀ i,IsH01Poisson Ω (f i) (P i))
    (hreg : ∀ i,ContDiffOn ℝ 2 (P i) (closure Ω)) :
    ∀ x ∈ Ω,-Laplacian.laplacian (fun y => ∑ i,P i y) x=∑ i,f i x := by
  intro x hx
  rw [laplacian_finite_sum_at Finset.univ P x (fun i _ =>
    ((hreg i x (subset_closure hx)).contDiffAt (mem_of_superset (hΩ.mem_nhds hx) subset_closure)))]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (poisson_pointwise_of_C2_representative hΩ (hf i) (hP i)
    ((hreg i).mono subset_closure) EventuallyEq.rfl x hx).1

/-- Both actual projected sums satisfy the literal finite-power sum Poisson
equations. No equation for the sum is supplied as a hypothesis. -/
theorem actual_projected_sum_equations {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n → V) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → V → ℝ)
    (hspec : ∀ i,
      IsH01Poisson Ω (fun x => (max (matchedCellV p κ hp hq ξ z i x) 0)^p)
        (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) ∧
      IsH01Poisson Ω (fun x => (max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
        (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) ∧
      ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (closure Ω) ∧
      ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (closure Ω)) :
    ∀ x ∈ Ω,
      -Laplacian.laplacian (fun y => ∑ i,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i y) x=
        ∑ i,(max (matchedCellV p κ hp hq ξ z i x) 0)^p ∧
      -Laplacian.laplacian (fun y => ∑ i,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i y) x=
        ∑ i,(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p) := by
  have hfU (i : Fin n) : ContinuousOn (fun y => (max (matchedCellV p κ hp hq ξ z i y) 0)^p) Ω :=
    (((matched_cells_contDiff_two p κ hp hq ξ z i).2.continuous.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith))).continuousOn
  have hfV (i : Fin n) : ContinuousOn (fun y => (max (matchedCellU p κ hp hq ξ z i y) 0)^(κ*p)) Ω :=
    (((matched_cells_contDiff_two p κ hp hq ξ z i).1.continuous.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith))).continuousOn
  intro x hx
  exact ⟨classical_weak_poisson_sum hΩ _ _ hfU (fun i => (hspec i).1)
      (fun i => (hspec i).2.2.1) x hx,
    classical_weak_poisson_sum hΩ _ _ hfV (fun i => (hspec i).2.1)
      (fun i => (hspec i).2.2.2) x hx⟩

end RadialPower.Residual
