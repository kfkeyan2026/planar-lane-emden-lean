import SharpActualHolderReturn
import SharpHolderCompactExtension

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

open Set Metric
open scoped Topology NNReal ENNReal

namespace PlanarArxiv.SchauderBridge

open RadialPower.SharpSchauder
open RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compact_C2Holder_actual_comp {S T : Set E} (hSc : IsCompact S)
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {g : E → E} (hg : ContDiff ℝ 2 g) (hmap : MapsTo g S T)
    {α K : NNReal} (_hα : 0 < α) (hα1 : α ≤ 1)
    (hK : HolderOnWith K α (iteratedFDeriv ℝ 2 g) S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : E → ℝ) (A : ℝ), 0 ≤ A →
      ActualC2HolderBound (α : ℝ) T v A →
      ActualC2HolderBound (α : ℝ) S (v ∘ g) (C * A) := by
  have hα0 : 0 ≤ (α : ℝ) := α.coe_nonneg
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hDg : ContDiff ℝ 1 (fderiv ℝ g) := by
    apply contDiffOn_univ.mp
    exact hg.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)
  have hD₂g : Continuous (iteratedFDeriv ℝ 2 g) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hg.contDiffAt.iteratedFDeriv_right
      (m := 0) (i := 2) (by norm_num)).continuousAt
  obtain ⟨M₁, hM₁⟩ := hSc.exists_bound_of_continuousOn hDg.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hSc.exists_bound_of_continuousOn hD₂g.continuousOn
  let D : ℝ := max 0 (max M₁ M₂)
  have hD : 0 ≤ D := le_max_left _ _
  have hgb : ∀ x ∈ S,
      ‖fderiv ℝ g x‖ ≤ D ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ D := by
    intro x hx
    exact ⟨(hM₁ x hx).trans ((le_max_left M₁ M₂).trans (le_max_right _ _)),
      (hM₂ x hx).trans ((le_max_right M₁ M₂).trans (le_max_right _ _))⟩
  obtain ⟨R, hSR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hSc.isBounded
  have hBc : IsCompact (closedBall (0 : E) R) := isCompact_closedBall _ _
  have hBconv : Convex ℝ (closedBall (0 : E) R) := convex_closedBall _ _
  obtain ⟨L₀, hL₀⟩ :=
    hg₁.contDiffOn.exists_lipschitzOnWith one_ne_zero hBconv hBc
  obtain ⟨L₁, hL₁⟩ :=
    hDg.contDiffOn.exists_lipschitzOnWith one_ne_zero hBconv hBc
  obtain ⟨B, hB, hBd⟩ := bounded_distance_holder_bound hSc.isBounded hα0 hα1'
  let J : ℝ := max ((L₁ : ℝ) * B) (K : ℝ)
  have hJ : 0 ≤ J := K.coe_nonneg.trans (le_max_right _ _)
  have hgh : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ J * dist x y ^ (α : ℝ) ∧
      ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ ≤
        J * dist x y ^ (α : ℝ) := by
    intro x hx y hy
    have ht : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    constructor
    · have hl : ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ (L₁ : ℝ) * dist x y := by
        simpa only [dist_eq_norm] using hL₁.dist_le_mul x (hSR hx) y (hSR hy)
      have hb := mul_le_mul_of_nonneg_left (hBd x hx y hy) L₁.coe_nonneg
      calc
        ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ (L₁ : ℝ) * dist x y := hl
        _ ≤ ((L₁ : ℝ) * B) * dist x y ^ (α : ℝ) := by
          simpa only [mul_assoc] using hb
        _ ≤ J * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) ht
    · have he : edist (iteratedFDeriv ℝ 2 g x) (iteratedFDeriv ℝ 2 g y) ≤
          (K : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
        apply hK <;> assumption
      have he' : dist (iteratedFDeriv ℝ 2 g x) (iteratedFDeriv ℝ 2 g y) ≤
          (K : ℝ) * dist x y ^ (α : ℝ) := by
        have hn : (K : ℝ≥0∞) * edist x y ^ (α : ℝ) ≠ ⊤ := by
          rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0]
          exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
        simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.coe_toReal,
          dist_edist] using ENNReal.toReal_mono hn he
      rw [dist_eq_norm] at he'
      exact he'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
  have hdist : ∀ x ∈ S, ∀ y ∈ S,
      dist (g x) (g y) ^ (α : ℝ) ≤ (L₀ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
    intro x hx y hy
    have hl : dist (g x) (g y) ≤ (L₀ : ℝ) * dist x y :=
      hL₀.dist_le_mul x (hSR hx) y (hSR hy)
    exact (Real.rpow_le_rpow dist_nonneg hl hα0).trans_eq
      (Real.mul_rpow L₀.coe_nonneg dist_nonneg)
  exact actual_C2_holder_comp_of_bounds hS hT hg hmap hD
    (Real.rpow_nonneg L₀.coe_nonneg _) hJ hgb hgh hdist

theorem actual_halfBall_return_uniform_C2Holder (T : E ≃ₜ E)
    (hT : ContDiff ℝ 2 T) (hTi : ContDiff ℝ 2 T.symm)
    {c : E} (hc : 0 ≤ c 1) {r : ℝ} (hr : 0 < r)
    {α KH : NNReal} (hα : 0 < α) (hα1 : α ≤ 1)
    (hKH : HolderOnWith KH α (iteratedFDeriv ℝ 2 (T.symm : E → E))
      (T '' (closedBall c r ∩ {x : E | 0 ≤ x 1}))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : E → ℝ) (N : ℝ), 0 ≤ N →
      ActualC2HolderBound (α : ℝ) (closedBall c r ∩ {x : E | 0 ≤ x 1}) v N →
      ActualC2HolderBound (α : ℝ)
        (T '' (closedBall c r ∩ {x : E | 0 ≤ x 1}))
        (v ∘ T.symm) (C * N) := by
  let S : Set E := closedBall c r ∩ {x : E | 0 ≤ x 1}
  have hS : UniqueDiffOn ℝ S := (halfBall_geometry hc hr).2.2.2
  have hSc : IsCompact S := (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hU : UniqueDiffOn ℝ (T '' S) := diffeomorph_uniqueDiffOn_image T
    (hT.differentiable (by norm_num)) (hTi.differentiable (by norm_num)) hS
  have hmap : MapsTo T.symm (T '' S) S := by
    rintro x ⟨y, hy, rfl⟩
    simpa using hy
  exact compact_C2Holder_actual_comp
    (hSc.image T.continuous) hU hS hTi hmap hα hα1 hKH

theorem actual_domain_patch_return_uniform_C2Holder (T : E ≃ₜ E)
    (hT : ContDiff ℝ 2 T) (hTi : ContDiff ℝ 2 T.symm)
    {Ω : Set E} {c : E} (hc : 0 ≤ c 1) {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hdom : ∀ x ∈ ball c R, T x ∈ Ω ↔ 0 < x 1)
    {α KH : NNReal} (hα : 0 < α) (hα1 : α ≤ 1)
    (hKH : HolderOnWith KH α (iteratedFDeriv ℝ 2 (T.symm : E → E))
      (T '' (closedBall c r ∩ {x : E | 0 ≤ x 1}))) :
    UniqueDiffOn ℝ (closure Ω ∩ (T '' ball c r)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (v : E → ℝ) (N : ℝ), 0 ≤ N →
      ActualC2HolderBound (α : ℝ) (closedBall c r ∩ {x : E | 0 ≤ x 1}) v N →
      ActualC2HolderBound (α : ℝ) (closure Ω ∩ (T '' ball c r))
        (v ∘ T.symm) (C * N) := by
  let S : Set E := closedBall c r ∩ {x : E | 0 ≤ x 1}
  let U : Set E := T '' ball c r
  have hU : IsOpen U := T.isOpenMap _ isOpen_ball
  have he : closure Ω ∩ U = (T '' S) ∩ U := by
    apply Set.Subset.antisymm
    · rintro y ⟨hy, x, hx, rfl⟩
      refine ⟨⟨x, ⟨ball_subset_closedBall hx, ?_⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
      exact (chart_closed_domain_iff T hc (lt_trans hr hrR) hdom
        (ball_subset_ball hrR.le hx)).mp hy
    · rintro y ⟨⟨x, hx, rfl⟩, z, hz, hez⟩
      have hzx : z = x := T.injective hez
      subst z
      exact ⟨(chart_closed_domain_iff T hc (lt_trans hr hrR) hdom
        (ball_subset_ball hrR.le hz)).mpr hx.2, ⟨x, hz, rfl⟩⟩
  have hS : UniqueDiffOn ℝ S := (halfBall_geometry hc hr).2.2.2
  have huniq : UniqueDiffOn ℝ (T '' S) := diffeomorph_uniqueDiffOn_image T
    (hT.differentiable (by norm_num)) (hTi.differentiable (by norm_num)) hS
  have huniq' : UniqueDiffOn ℝ (closure Ω ∩ U) := by
    rw [he]
    exact huniq.inter hU
  refine ⟨huniq', ?_⟩
  obtain ⟨C, hC, hCb⟩ :=
    actual_halfBall_return_uniform_C2Holder T hT hTi hc hr hα hα1 hKH
  refine ⟨C, hC, ?_⟩
  intro v N hN hv
  have h := (hCb v N hN hv).inter_open hU
  change ActualC2HolderBound (α : ℝ) (closure Ω ∩ U) (v ∘ T.symm) (C * N)
  rw [he]
  exact h

end PlanarArxiv.SchauderBridge
