import LinearBarrierConstruction
import LinearCoupledComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace RadialPower.LinearBarrier

theorem exteriorDomain_eq_difference {n : ℕ} (Ω : Set Plane) (R : ℝ)
    (δ : Fin n→ℝ) (ξ : Fin n→Plane) :
    exteriorDomain Ω R δ ξ=Ω\⋃i,closedBall (ξ i) (R*δ i) := by
  ext x
  simp [exteriorDomain,Metric.mem_closedBall,dist_eq_norm,not_le]

theorem exteriorDomain_isOpen {n : ℕ} {Ω : Set Plane} (hΩ : IsOpen Ω)
    (R : ℝ) (δ : Fin n→ℝ) (ξ : Fin n→Plane) :
    IsOpen (exteriorDomain Ω R δ ξ) := by
  have he : exteriorDomain Ω R δ ξ=Ω∩⋂i,{x : Plane | R*δ i<‖x-ξ i‖} := by
    ext x
    simp [exteriorDomain]
  rw [he]
  exact hΩ.inter (isOpen_iInter_of_finite (fun _=>isOpen_lt continuous_const
    (continuous_id.sub continuous_const).norm))

theorem closure_exteriorDomain_subset {n : ℕ} (Ω : Set Plane) (R : ℝ)
    (δ : Fin n→ℝ) (ξ : Fin n→Plane) :
    closure (exteriorDomain Ω R δ ξ)⊆{x | x∈closure Ω ∧ ∀i,R*δ i≤‖x-ξ i‖} := by
  have he : IsClosed {x : Plane | x∈closure Ω ∧ ∀i,R*δ i≤‖x-ξ i‖} := by
    have hset : {x : Plane | x∈closure Ω ∧ ∀i,R*δ i≤‖x-ξ i‖}=
        closure Ω∩⋂i,{x : Plane | R*δ i≤‖x-ξ i‖} := by ext x; simp
    rw [hset]
    exact isClosed_closure.inter (isClosed_iInter (fun _=>isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm))
  exact closure_minimal (fun x hx=>⟨subset_closure hx.1,fun i=>(hx.2 i).le⟩) he

theorem frontier_exteriorDomain_cases {n : ℕ} {Ω : Set Plane} (hΩ : IsOpen Ω)
    (R : ℝ) (δ : Fin n→ℝ) (ξ : Fin n→Plane) {x : Plane}
    (hx : x∈frontier (exteriorDomain Ω R δ ξ)) :
    x∈frontier Ω ∨ ∃i,x∈closedBall (ξ i) (R*δ i) := by
  classical
  by_cases hcore : ∃i,x∈closedBall (ξ i) (R*δ i)
  · exact Or.inr hcore
  · left
    have hcl := (closure_exteriorDomain_subset Ω R δ ξ (frontier_subset_closure hx)).1
    refine ⟨hcl,?_⟩
    rw [hΩ.interior_eq]
    intro hxΩ
    have hd : x∈exteriorDomain Ω R δ ξ := by
      refine ⟨hxΩ,?_⟩
      intro i
      by_contra hh
      apply hcore
      exact ⟨i,by simpa only [Metric.mem_closedBall,dist_eq_norm] using le_of_not_gt hh⟩
    apply hx.2
    simpa only [(exteriorDomain_isOpen hΩ R δ ξ).interior_eq] using hd

theorem barrier_continuousOn_closed_exterior {n : ℕ} {Ω : Set Plane}
    {w : Plane→ℝ} (hw : ContinuousOn w (closure Ω)) {σ R : ℝ}
    (hR : 0<R) {δ : Fin n→ℝ} (hδ : ∀i,0<δ i) (ξ : Fin n→Plane) :
    ContinuousOn (barrier w σ R δ ξ) (closure (exteriorDomain Ω R δ ξ)) := by
  have hsub := closure_exteriorDomain_subset Ω R δ ξ
  apply (continuousOn_const.add (hw.mono (fun x hx=>(hsub hx).1))).add
  apply continuousOn_finsetSum
  intro i _ x hx
  have hn : x≠ξ i := sub_ne_zero.mp (norm_pos_iff.mp
    ((mul_pos hR (hδ i)).trans_le ((hsub hx).2 i)))
  exact (radialBracket_contDiffAt (σ:=σ) (mul_pos hR (hδ i)) hn).continuousAt.continuousWithinAt

/-- Bounds of the same actual barrier extend to the actual punctured-domain
closure by continuity, including both the outer and hole boundaries. -/
theorem barrier_bounds_on_closure {n : ℕ} {Ω : Set Plane} {w : Plane→ℝ}
    (hw : ContinuousOn w (closure Ω)) {σ R U : ℝ} (hR : 0<R)
    {δ : Fin n→ℝ} (hδ : ∀i,0<δ i) (ξ : Fin n→Plane)
    (hb : ∀x∈exteriorDomain Ω R δ ξ,1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤U) :
    ∀x∈closure (exteriorDomain Ω R δ ξ),1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤U := by
  have hc := barrier_continuousOn_closed_exterior (σ:=σ) hw hR hδ ξ
  have hlo : IsClosed {x : Plane | x∈closure (exteriorDomain Ω R δ ξ) ∧ 1≤barrier w σ R δ ξ x} :=
    isClosed_closure.isClosed_le continuousOn_const hc
  have hup : IsClosed {x : Plane | x∈closure (exteriorDomain Ω R δ ξ) ∧ barrier w σ R δ ξ x≤U} :=
    isClosed_closure.isClosed_le hc continuousOn_const
  have hl := closure_minimal (s:=exteriorDomain Ω R δ ξ)
    (t:={x : Plane | x∈closure (exteriorDomain Ω R δ ξ) ∧ 1≤barrier w σ R δ ξ x})
    (fun x hx=>⟨subset_closure hx,(hb x hx).1⟩) hlo
  have hu := closure_minimal (s:=exteriorDomain Ω R δ ξ)
    (t:={x : Plane | x∈closure (exteriorDomain Ω R δ ξ) ∧ barrier w σ R δ ξ x≤U})
    (fun x hx=>⟨subset_closure hx,(hb x hx).2⟩) hup
  exact fun x hx=>⟨(hl hx).2,(hu hx).2⟩

end RadialPower.LinearBarrier
