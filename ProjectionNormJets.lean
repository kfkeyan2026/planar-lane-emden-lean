import RadialLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.MetricSpace.ProperSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionSpatial

abbrev Plane := RadialLaplacian.Plane

/-- A genuine common bound for every ordinary Frechet jet through the
fixed order on a compact annulus. The annulus may be empty. -/
theorem norm_jets_uniform_on_annulus (N : ℕ) {d R : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : Plane, d ≤ ‖x‖ → ‖x‖ ≤ R →
      ContDiffAt ℝ N (fun y : Plane => ‖y‖) x ∧
      ∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n (fun y : Plane => ‖y‖) x‖ ≤ K := by
  let S : Set Plane := Metric.closedBall 0 R ∩ {x : Plane | d ≤ ‖x‖}
  have hS : IsCompact S :=
    (isCompact_closedBall (0 : Plane) R).inter_right (isClosed_le continuous_const continuous_norm)
  have hsmooth (x : Plane) (hx : x ∈ S) :
      ContDiffAt ℝ N (fun y : Plane => ‖y‖) x :=
    contDiffAt_norm ℝ (norm_pos_iff.mp (hd.trans_le hx.2))
  have hb (j : Fin (N+1)) : ∃ C : ℝ, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ (j : ℕ) (fun y : Plane => ‖y‖) x‖ ≤ C := by
    apply hS.exists_bound_of_continuousOn
    intro x hx
    exact ((hsmooth x hx).continuousAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt)).continuousWithinAt
  choose C hC using hb
  let K : ℝ := max 1 (∑ j : Fin (N+1), |C j|)
  refine ⟨K,le_max_left _ _,?_⟩
  intro x hdx hxR
  have hx : x ∈ S := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hxR,hdx⟩
  refine ⟨hsmooth x hx,?_⟩
  intro n hn
  let j : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  calc
    ‖iteratedFDeriv ℝ n (fun y : Plane => ‖y‖) x‖ ≤ C j := hC j x hx
    _ ≤ |C j| := le_abs_self _
    _ ≤ ∑ i : Fin (N+1), |C i| := Finset.single_le_sum
      (fun i _ => abs_nonneg (C i)) (Finset.mem_univ j)
    _ ≤ K := le_max_right _ _

/-- Translation does not change the actual multilinear jet. -/
theorem translated_norm_iteratedFDeriv (n : ℕ) (ξ x : Plane) :
    iteratedFDeriv ℝ n (fun y : Plane => ‖y-ξ‖) x =
      iteratedFDeriv ℝ n (fun y : Plane => ‖y‖) (x-ξ) :=
  iteratedFDeriv_comp_sub n ξ x

/-- The same constant works for all centres, all spatial points in the
translated annulus, and every derivative order up to N. -/
theorem translated_norm_jets_uniform_on_annulus (N : ℕ) {d R : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ξ x : Plane, d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
      ContDiffAt ℝ N (fun y : Plane => ‖y-ξ‖) x ∧
      ∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n (fun y : Plane => ‖y-ξ‖) x‖ ≤ K := by
  obtain ⟨K,hK,hbound⟩ := norm_jets_uniform_on_annulus N (R := R) hd
  refine ⟨K,hK,?_⟩
  intro ξ x hdx hxR
  obtain ⟨hsmooth,hjets⟩ := hbound (x-ξ) hdx hxR
  refine ⟨hsmooth.comp x (contDiffAt_id.sub contDiffAt_const),?_⟩
  intro n hn
  rw [translated_norm_iteratedFDeriv]
  exact hjets n hn

theorem translated_norm_three_jets_uniform_on_annulus {d R : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ξ x : Plane, d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
      ContDiffAt ℝ 3 (fun y : Plane => ‖y-ξ‖) x ∧
      ∀ n : ℕ, n ≤ 3 → ‖iteratedFDeriv ℝ n (fun y : Plane => ‖y-ξ‖) x‖ ≤ K :=
  translated_norm_jets_uniform_on_annulus 3 hd

end RadialPower.ProjectionSpatial

#print axioms RadialPower.ProjectionSpatial.norm_jets_uniform_on_annulus
#print axioms RadialPower.ProjectionSpatial.translated_norm_iteratedFDeriv
#print axioms RadialPower.ProjectionSpatial.translated_norm_jets_uniform_on_annulus
#print axioms RadialPower.ProjectionSpatial.translated_norm_three_jets_uniform_on_annulus
