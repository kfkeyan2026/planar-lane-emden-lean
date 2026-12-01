import DifferentialGeometry.Topology.FixedPoint.NearIdentityHitsCenter
import Mathlib.Analysis.Calculus.FDeriv.Basic

set_option autoImplicit false

open Filter
open scoped Topology

namespace RadialPower.CenterSelection

theorem nondegenerate_zero_stable_within {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {f : E → E} {a : E} (A : E ≃L[ℝ] E)
    (hz : f a = 0) (hd : HasFDerivAt f A.toContinuousLinearMap a)
    (Rmax : ℝ) (hRmax : 0 < Rmax) :
    ∃ R C ε0 : ℝ, 0 < R ∧ R ≤ Rmax ∧ 0 < C ∧ 0 < ε0 ∧
      ∀ (g : E → E) (ε : ℝ), 0 ≤ ε → ε < ε0 →
        ContinuousOn g (Metric.closedBall a R) →
        (∀ x ∈ Metric.closedBall a R, ‖g x - f x‖ ≤ ε) →
        (∃ x ∈ Metric.ball a R, g x = 0) ∧
        (∀ x ∈ Metric.closedBall a R, g x = 0 → ‖x - a‖ ≤ C * ε) := by
  let B : E →L[ℝ] E := A.symm.toContinuousLinearMap
  let K : ℝ := ‖B‖ + 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hBK : ‖B‖ ≤ K := by
    dsimp [K]
    linarith
  have hsmall :
      ∀ᶠ x in nhds a,
        ‖f x - f a - A.toContinuousLinearMap (x - a)‖ ≤
          (4 * K)⁻¹ * ‖x - a‖ :=
    hd.isLittleO.bound (by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  let R : ℝ := min (r / 2) Rmax
  have hR : 0 < R := by
    exact lt_min (by positivity) hRmax
  have hRhalf : R ≤ r / 2 := min_le_left _ _
  have hRmaxBound : R ≤ Rmax := min_le_right _ _
  have hrem (x : E) (hx : x ∈ Metric.closedBall a R) :
      ‖B (f x) - (x - a)‖ ≤ ‖x - a‖ / 4 := by
    have hxR : ‖x - a‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hxr : x ∈ Metric.ball a r := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hb := hball hxr
    have hid :
        B (f x - f a - A.toContinuousLinearMap (x - a)) =
          B (f x) - (x - a) := by
      simp [B, hz]
    calc
      ‖B (f x) - (x - a)‖ =
          ‖B (f x - f a - A.toContinuousLinearMap (x - a))‖ := by
            rw [hid]
      _ ≤ ‖B‖ * ‖f x - f a - A.toContinuousLinearMap (x - a)‖ :=
        B.le_opNorm _
      _ ≤ K * ((4 * K)⁻¹ * ‖x - a‖) :=
        mul_le_mul hBK hb (norm_nonneg _) (le_of_lt hK)
      _ = ‖x - a‖ / 4 := by
        field_simp [ne_of_gt hK]
  refine ⟨R, 2 * K, R / (4 * K), hR, hRmaxBound,
    by positivity, by positivity, ?_⟩
  intro g ε hε hεsmall hg hclose
  have hεR : 4 * K * ε < R := by
    have ht := (lt_div_iff₀ (show 0 < 4 * K by positivity)).mp hεsmall
    nlinarith
  have hpert (x : E) (hx : x ∈ Metric.closedBall a R) :
      ‖B (g x - f x)‖ ≤ K * ε := by
    calc
      ‖B (g x - f x)‖ ≤ ‖B‖ * ‖g x - f x‖ := B.le_opNorm _
      _ ≤ K * ε :=
        mul_le_mul hBK (hclose x hx) (norm_nonneg _) (le_of_lt hK)
  have hrate (x : E) (hx : x ∈ Metric.closedBall a R)
      (hzero : g x = 0) : ‖x - a‖ ≤ 2 * K * ε := by
    have hfbound : ‖B (f x)‖ ≤ K * ε := by
      have hp := hpert x hx
      simpa [hzero] using hp
    have ht := norm_add_le (x - a - B (f x)) (B (f x))
    have hrev : ‖x - a - B (f x)‖ = ‖B (f x) - (x - a)‖ :=
      norm_sub_rev _ _
    rw [sub_add_cancel, hrev] at ht
    have hm := hrem x hx
    nlinarith
  let H : E → E := fun x => a + B (g x)
  have hH : ContinuousOn H (Metric.closedBall a R) :=
    continuousOn_const.add (B.continuous.comp_continuousOn hg)
  have hnear (x : E) (hx : x ∈ Metric.closedBall a R) :
      ‖H x - x‖ ≤ R := by
    have hxR : ‖x - a‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hid :
        H x - x = B (g x - f x) + (B (f x) - (x - a)) := by
      dsimp [H]
      rw [map_sub]
      abel
    rw [hid]
    have ht := norm_add_le (B (g x - f x)) (B (f x) - (x - a))
    have hp := hpert x hx
    have hm := hrem x hx
    nlinarith
  obtain ⟨x, hx, hcenter⟩ :=
    DifferentialGeometry.Topology.FixedPoint.exists_eq_center_of_norm_sub_le
      H (le_of_lt hR) hH hnear
  have hzero : g x = 0 := by
    have hBx : B (g x) = 0 := by
      have hh : a + B (g x) = a + 0 := by
        simpa only [H, add_zero] using hcenter
      exact add_left_cancel hh
    apply A.symm.injective
    simpa [B] using hBx
  constructor
  · refine ⟨x, ?_, hzero⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hxrate := hrate x hx hzero
    nlinarith
  · intro y hy hyzero
    simpa only [mul_assoc] using hrate y hy hyzero

theorem nondegenerate_zero_stable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {f : E → E} {a : E} (A : E ≃L[ℝ] E)
    (hz : f a = 0) (hd : HasFDerivAt f A.toContinuousLinearMap a) :
    ∃ R C ε0 : ℝ, 0 < R ∧ 0 < C ∧ 0 < ε0 ∧
      ∀ (g : E → E) (ε : ℝ), 0 ≤ ε → ε < ε0 →
        ContinuousOn g (Metric.closedBall a R) →
        (∀ x ∈ Metric.closedBall a R, ‖g x - f x‖ ≤ ε) →
        (∃ x ∈ Metric.ball a R, g x = 0) ∧
        (∀ x ∈ Metric.closedBall a R, g x = 0 → ‖x - a‖ ≤ C * ε) := by
  obtain ⟨R, C, ε0, hR, _, hC, hε0, hstable⟩ :=
    nondegenerate_zero_stable_within A hz hd 1 (by norm_num)
  exact ⟨R, C, ε0, hR, hC, hε0, hstable⟩

end RadialPower.CenterSelection
