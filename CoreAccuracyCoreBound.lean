import CoreGlobalCoreNorm
import NonlinearClosedBackground

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace RadialPower.CoreAccuracy
open LinearBarrier Residual NonlinearFixedPoint LinearInverse ProjectedLinear ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The open-core norm depends only on the functions inside each actual ball. -/
theorem corePairNorm_congr_on_balls {N : ℕ} {R : ℝ} {δ : Fin N → ℝ}
    {ξ : Fin N → E} {u v u' v' : E → ℝ}
    (hu : ∀i,EqOn u u' (ball (ξ i) (R*δ i)))
    (hv : ∀i,EqOn v v' (ball (ξ i) (R*δ i))) :
    corePairNorm R δ ξ u v=corePairNorm R δ ξ u' v' := by
  unfold corePairNorm
  congr 2
  funext i
  rw [starGauge_eq_of_eqOn (hu i),starGauge_eq_of_eqOn (hv i)]

/-- Each separate open-ball supremum is bounded by its own closed global
norm before the finite maximum is taken. There is no factor-two loss. -/
theorem corePairNorm_le_closed_pair_norm {N : ℕ} (hN : 0 < N) {Ω : Set E}
    (R : ℝ) (δ : Fin N → ℝ) (ξ : Fin N → E)
    (W : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) {u v : E → ℝ}
    (hrep : ∀x : closure Ω,u x=W.1 x ∧ v x=W.2 x)
    (hballs : ∀i,closedBall (ξ i) (R*δ i)⊆closure Ω) :
    corePairNorm R δ ξ u v ≤ ‖W.1‖+‖W.2‖ := by
  have he : (range (fun i : Fin N=>starGauge (ball (ξ i) (R*δ i)) (fun _=>1) u+
      starGauge (ball (ξ i) (R*δ i)) (fun _=>1) v)).Nonempty :=
    ⟨_,mem_range_self (⟨0,hN⟩ : Fin N)⟩
  apply csSup_le he
  rintro y ⟨i,rfl⟩
  have hu : starGauge (ball (ξ i) (R*δ i)) (fun _=>1) u ≤ ‖W.1‖ := by
    apply (starGauge_bound (norm_nonneg W.1) ?_).2
    intro x hx
    have hxc := hballs i (ball_subset_closedBall hx)
    rw [div_one,(hrep ⟨x,hxc⟩).1]
    exact (Real.norm_eq_abs _).symm.trans_le (W.1.norm_coe_le_norm ⟨x,hxc⟩)
  have hv : starGauge (ball (ξ i) (R*δ i)) (fun _=>1) v ≤ ‖W.2‖ := by
    apply (starGauge_bound (norm_nonneg W.2) ?_).2
    intro x hx
    have hxc := hballs i (ball_subset_closedBall hx)
    rw [div_one,(hrep ⟨x,hxc⟩).2]
    exact (Real.norm_eq_abs _).symm.trans_le (W.2.norm_coe_le_norm ⟨x,hxc⟩)
  exact add_le_add hu hv

/-- Closed representatives give exactly the original physical error inside
every actual core ball. No extension outside Omega affects this norm. -/
theorem closed_core_error_eq_physical {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}
    (d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) {U V : E → ℝ}
    (hrep : ∀x : closure Ω,z.1 x=U x ∧ z.2 x=V x)
    {R : ℝ} {δ : Fin N → ℝ} {ξ : Fin N → E}
    (hballs : ∀i,closedBall (ξ i) (R*δ i)⊆closure Ω) :
    corePairNorm R δ ξ (closedDatumExtension (z.1-d.closedU))
      (closedDatumExtension (z.2-d.closedV))=
      corePairNorm R δ ξ (fun x=>U x-d.sumU x) (fun x=>V x-d.sumV x) := by
  apply corePairNorm_congr_on_balls
  · intro i x hx
    have hc := hballs i (ball_subset_closedBall hx)
    simp only [closedDatumExtension_apply _ x hc,BoundedContinuousFunction.sub_apply,
      ActualLinearBackground.closedU,closedContinuousDatum_apply,(hrep ⟨x,hc⟩).1]
  · intro i x hx
    have hc := hballs i (ball_subset_closedBall hx)
    simp only [closedDatumExtension_apply _ x hc,BoundedContinuousFunction.sub_apply,
      ActualLinearBackground.closedV,closedContinuousDatum_apply,(hrep ⟨x,hc⟩).2]

end RadialPower.CoreAccuracy
