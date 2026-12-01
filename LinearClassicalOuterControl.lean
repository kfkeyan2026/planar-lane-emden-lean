import LinearExteriorDomain
import ResidualWeightFacts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace RadialPower.LinearBarrier

/-- Actual classical exterior comparison on the punctured domain, followed
by the inner/outer split. The core bound controls the real hole boundary;
the original outer boundary is zero. No C2 regularity of |u| or |v| occurs. -/
theorem classical_outer_control {n : ℕ} {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {u v w a b f g : Plane→ℝ}
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (hu2 : ∀x∈Ω,ContDiffAt ℝ 2 u x) (hv2 : ∀x∈Ω,ContDiffAt ℝ 2 v x)
    (hzero : ∀x∈frontier Ω,u x=0 ∧ v x=0)
    (hw : ContinuousOn w (closure Ω)) {σ R U c H M : ℝ}
    (hR : 0<R) (hU : 0≤U) (hc : 0<c) (hH : 0≤H) (hM : 0≤M)
    {δ : Fin n→ℝ} (hδ : ∀i,0<δ i) (ξ : Fin n→Plane)
    (ha : ∀x∈Ω,0≤a x) (hb : ∀x∈Ω,0≤b x)
    (heqU : ∀x∈Ω,-Laplacian.laplacian u x=a x*v x+f x)
    (heqV : ∀x∈Ω,-Laplacian.laplacian v x=b x*u x+g x)
    (hsource : ∀x∈Ω,|f x|+|g x|≤H*Residual.residualWeight σ δ ξ x)
    (hcore : ∀i,∀x∈closure Ω,x∈closedBall (ξ i) (R*δ i)→|u x|+|v x|≤M)
    (hbar : ∀x∈exteriorDomain Ω R δ ξ,
      ContDiffAt ℝ 2 (barrier w σ R δ ξ) x ∧
      1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤U ∧
      c*Residual.residualWeight σ δ ξ x≤ -Laplacian.laplacian (barrier w σ R δ ξ) x-
        (a x+b x)*barrier w σ R δ ξ x) :
    ∀x∈Ω,|u x|+|v x|≤(1+U)*(M+H/c) := by
  let D := exteriorDomain Ω R δ ξ
  have hD : IsOpen D := exteriorDomain_isOpen hΩ R δ ξ
  have hDsub : D⊆Ω := fun x hx=>hx.1
  have hcl : closure D⊆closure Ω := closure_mono hDsub
  have hBc : ContinuousOn (barrier w σ R δ ξ) (closure D) :=
    barrier_continuousOn_closed_exterior hw hR hδ ξ
  have hBb : ∀x∈closure D,1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤U :=
    barrier_bounds_on_closure hw hR hδ ξ (fun x hx=>⟨(hbar x hx).2.1,(hbar x hx).2.2.1⟩)
  have hbound : ∀x∈frontier D,|u x|+|v x|≤M*barrier w σ R δ ξ x := by
    intro x hx
    have hbx := (hBb x (frontier_subset_closure hx)).1
    rcases frontier_exteriorDomain_cases hΩ R δ ξ hx with houter | ⟨i,hi⟩
    · rw [(hzero x houter).1,(hzero x houter).2,abs_zero,zero_add]
      exact mul_nonneg hM (zero_le_one.trans hbx)
    · exact (hcore i x (hcl (frontier_subset_closure hx)) hi).trans
        (by nlinarith)
  have hcmp := ProjectedLinear.coupled_barrier_comparison hD (hΩb.subset hDsub)
    (hu.mono hcl) (hv.mono hcl) hBc
    (fun x hx=>hu2 x hx.1) (fun x hx=>hv2 x hx.1)
    (fun x hx=>(hbar x hx).1)
    (fun x hx=>zero_lt_one.trans_le (hBb x hx).1)
    (fun x hx=>ha x hx.1) (fun x hx=>hb x hx.1)
    (fun x hx=>heqU x hx.1) (fun x hx=>heqV x hx.1)
    hc hH hM
    (fun x _=>zero_lt_one.trans_le (Residual.residualWeight_bounds σ δ ξ hδ x).1)
    (fun x hx=>(hbar x hx).2.2.2) (fun x hx=>hsource x hx.1) hbound
  have hMH : 0≤M+H/c := add_nonneg hM (div_nonneg hH hc.le)
  intro x hx
  by_cases hxc : ∃i,x∈closedBall (ξ i) (R*δ i)
  · obtain ⟨i,hi⟩ := hxc
    have hh := hcore i x (subset_closure hx) hi
    have hh1 : M≤M+H/c := le_add_of_nonneg_right (div_nonneg hH hc.le)
    have hh2 : M+H/c≤(1+U)*(M+H/c) := by nlinarith
    exact hh.trans (hh1.trans hh2)
  · have hxD : x∈D := by
      refine ⟨hx,?_⟩
      intro i
      by_contra hh
      apply hxc
      exact ⟨i,by simpa only [Metric.mem_closedBall,dist_eq_norm] using le_of_not_gt hh⟩
    have hh := hcmp x (subset_closure hxD)
    have hh2 := mul_le_mul_of_nonneg_left (hbar x hxD).2.2.1 hMH
    nlinarith

end RadialPower.LinearBarrier
