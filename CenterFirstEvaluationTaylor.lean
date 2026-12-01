import SignedGreenHolderTaylor
import MatchingGreenTaylorBound
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace RadialPower.ReducedEquations

theorem contDiffAt_two_local_quadratic
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {a : X} (hf : ContDiffAt ℝ 2 f a) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ b ∈ ball a r,
      ‖f b - f a - fderiv ℝ f a (b - a)‖ ≤ C * ‖b - a‖ ^ 2 := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) a :=
    hf.fderiv_right (by norm_num)
  obtain ⟨L, t, ht, hLip⟩ := hfd.exists_lipschitzOnWith
  have hnear : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ 2 f z :=
    hf.eventually (by norm_num)
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (inter_mem ht hnear)
  have hderiv :
      ∀ z ∈ ball a r,
        HasFDerivWithinAt f (fderiv ℝ f z) (ball a r) z := by
    intro z hz
    have hcz : ContDiffAt ℝ 2 f z := (hball hz).2
    exact (hcz.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hholder :
      ∀ z ∈ ball a r, ∀ w ∈ ball a r,
        ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤
          (L : ℝ) * ‖z - w‖ ^ (1 : ℝ) := by
    intro z hz w hw
    simpa only [Real.rpow_one] using
      hLip.norm_sub_le (hball hz).1 (hball hw).1
  refine ⟨r, (L : ℝ) + 1, hr, by positivity, ?_⟩
  intro b hb
  have hrem := RadialPower.SignedGreen.holder_first_order_taylor
    (convex_ball a r) hderiv L.coe_nonneg
    (show (0 : ℝ) ≤ 1 by norm_num) hholder
    (mem_ball_self hr) hb
  have hrem' :
      ‖f b - f a - fderiv ℝ f a (b - a)‖ ≤
        (L : ℝ) * ‖b - a‖ ^ 2 := by
    simpa only [Real.rpow_one, pow_two, mul_assoc] using hrem
  exact hrem'.trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

private theorem quadratic_sum_bound
    {p s l u v : ℝ}
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hl : 0 ≤ l)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    p * u ^ 2 + s * v ^ 2 + l * v * u ≤
      (p + s + l + 1) * (u + v) ^ 2 := by
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have hu2 : u ^ 2 ≤ (u + v) ^ 2 := by
    nlinarith [sq_nonneg v]
  have hv2 : v ^ 2 ≤ (u + v) ^ 2 := by
    nlinarith [sq_nonneg u]
  have hvu : v * u ≤ (u + v) ^ 2 := by
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hp' := mul_le_mul_of_nonneg_left hu2 hp
  have hs' := mul_le_mul_of_nonneg_left hv2 hs
  have hl' := mul_le_mul_of_nonneg_left hvu hl
  nlinarith [sq_nonneg (u + v)]

theorem continuousMap_evaluation_local_quadratic
    {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K Ω : Set X} [CompactSpace K] (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (A : P → C(K, Y)) (f : P → X → Y) (D : X → P →L[ℝ] Y)
    {a : P} {x : X} (hx : x ∈ Ω)
    (he : ∀ q, ∀ y, ∀ hy : y ∈ Ω, f q y = A q ⟨y, hΩK hy⟩)
    (hA : ContDiffAt ℝ 2 A a) (hf : ContDiffAt ℝ 2 (f a) x)
    (hD : ContDiffAt ℝ 1 D x)
    (hDe : ∀ y, ∀ hy : y ∈ Ω, ∀ v : P,
      D y v = (fderiv ℝ A a v) ⟨y, hΩK hy⟩) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ q ∈ ball a r, ∀ y ∈ ball x r,
      ‖f q y - f a x - D x (q - a) - fderiv ℝ (f a) x (y - x)‖ ≤
        C * (‖q - a‖ + ‖y - x‖) ^ 2 := by
  obtain ⟨rp, Cp, hrp, hCp, hpTaylor⟩ :=
    contDiffAt_two_local_quadratic hA
  obtain ⟨rx, Cx, hrx, hCx, hxTaylor⟩ :=
    contDiffAt_two_local_quadratic hf
  obtain ⟨L, U, hU, hLip⟩ := hD.exists_lipschitzOnWith
  have hspatial : ball x rx ∩ U ∩ Ω ∈ 𝓝 x :=
    inter_mem (inter_mem (ball_mem_nhds x hrx) hU) (hΩ.mem_nhds hx)
  obtain ⟨rs, hrs, hsub⟩ := Metric.mem_nhds_iff.mp hspatial
  let r : ℝ := min rp rs
  have hr : 0 < r := lt_min hrp hrs
  have hrrp : r ≤ rp := min_le_left _ _
  have hrrs : r ≤ rs := min_le_right _ _
  refine ⟨r, Cp + Cx + (L : ℝ) + 1, hr, by positivity, ?_⟩
  intro q hq y hy
  have hqp : q ∈ ball a rp :=
    (ball_subset_ball hrrp) hq
  have hys : y ∈ ball x rs :=
    (ball_subset_ball hrrs) hy
  have hydata := hsub hys
  have hyx : y ∈ ball x rx := hydata.1.1
  have hyU : y ∈ U := hydata.1.2
  have hyΩ : y ∈ Ω := hydata.2
  have hxU : x ∈ U := (hsub (mem_ball_self hrs)).1.2
  have hp :
      ‖f q y - f a y - D y (q - a)‖ ≤ Cp * ‖q - a‖ ^ 2 := by
    have heval :=
      (A q - A a - fderiv ℝ A a (q - a)).norm_coe_le_norm
        ⟨y, hΩK hyΩ⟩
    have hbound := heval.trans (hpTaylor q hqp)
    simpa only [ContinuousMap.sub_apply, he q y hyΩ, he a y hyΩ,
      hDe y hyΩ (q - a)] using hbound
  have hs :
      ‖f a y - f a x - fderiv ℝ (f a) x (y - x)‖ ≤
        Cx * ‖y - x‖ ^ 2 :=
    hxTaylor y hyx
  have hm :
      ‖(D y - D x) (q - a)‖ ≤
        (L : ℝ) * ‖y - x‖ * ‖q - a‖ := by
    calc
      ‖(D y - D x) (q - a)‖ ≤ ‖D y - D x‖ * ‖q - a‖ :=
        (D y - D x).le_opNorm (q - a)
      _ ≤ ((L : ℝ) * ‖y - x‖) * ‖q - a‖ :=
        mul_le_mul_of_nonneg_right
          (hLip.norm_sub_le hyU hxU) (norm_nonneg _)
  have hsplit :
      f q y - f a x - D x (q - a) - fderiv ℝ (f a) x (y - x) =
        (f q y - f a y - D y (q - a)) +
        (f a y - f a x - fderiv ℝ (f a) x (y - x)) +
        (D y - D x) (q - a) := by
    simp only [sub_apply]
    abel
  calc
    ‖f q y - f a x - D x (q - a) - fderiv ℝ (f a) x (y - x)‖ ≤
        ‖f q y - f a y - D y (q - a)‖ +
        ‖f a y - f a x - fderiv ℝ (f a) x (y - x)‖ +
        ‖(D y - D x) (q - a)‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ Cp * ‖q - a‖ ^ 2 + Cx * ‖y - x‖ ^ 2 +
        (L : ℝ) * ‖y - x‖ * ‖q - a‖ :=
      add_le_add (add_le_add hp hs) hm
    _ ≤ (Cp + Cx + (L : ℝ) + 1) *
        (‖q - a‖ + ‖y - x‖) ^ 2 :=
      quadratic_sum_bound hCp.le hCx.le L.coe_nonneg
        (norm_nonneg _) (norm_nonneg _)

end RadialPower.ReducedEquations
