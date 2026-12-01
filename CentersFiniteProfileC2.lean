import FinitePowerLocalSources
import NonlinearProfilePlanarJets
import RadialShootingPlanar

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace RadialPower

open Set RadialShooting
open scoped ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem radial_difference_jets
    {w dw f v dv g : ℝ → ℝ}
    (a : RegularEquation w dw f) (b : RegularEquation v dv g)
    (ha : dw 0 = 0) (hb : dv 0 = 0)
    {M N : ℝ}
    (hf : ∀ r ≥ 0, |f r - f 0| ≤ M * r ^ 2)
    (hg : ∀ r ≥ 0, |g r - g 0| ≤ N * r ^ 2)
    {H R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hsource : ∀ r ∈ Icc 0 R, |f r - g r| ≤ H) :
    ContDiff ℝ 2 (fun y : E => w ‖y‖ - v ‖y‖) ∧
    ∀ x : E, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ 1 (fun y : E => w ‖y‖ - v ‖y‖) x‖ ≤
        (H / 2) * R ∧
      ‖iteratedFDeriv ℝ 2 (fun y : E => w ‖y‖ - v ‖y‖) x‖ ≤
        5 * H / 2 := by
  have hw : ContDiff ℝ 2 (fun y : E => w ‖y‖) :=
    a.radial_contDiff_two ha hf
  have hv : ContDiff ℝ 2 (fun y : E => v ‖y‖) :=
    b.radial_contDiff_two hb hg
  have hdw : Differentiable ℝ (fun y : E => w ‖y‖) :=
    hw.differentiable (by norm_num)
  have hdv : Differentiable ℝ (fun y : E => v ‖y‖) :=
    hv.differentiable (by norm_num)
  have heq :
      fderiv ℝ (fun y : E => w ‖y‖ - v ‖y‖) =
        fun y => fderiv ℝ (fun z : E => w ‖z‖) y -
          fderiv ℝ (fun z : E => v ‖z‖) y := by
    funext y
    exact fderiv_sub (hdw y) (hdv y)
  have hfw : Differentiable ℝ (fderiv ℝ (fun y : E => w ‖y‖)) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfv : Differentiable ℝ (fderiv ℝ (fun y : E => v ‖y‖)) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  refine ⟨hw.sub hv, ?_⟩
  intro x hx
  constructor
  · rw [norm_iteratedFDeriv_one, heq]
    exact (a.planar_gradient_difference_bound b ha hb hR hsource hx).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))
  · have hn :
        ‖fderiv ℝ (fderiv ℝ
          (fun y : E => w ‖y‖ - v ‖y‖)) x‖ =
        ‖iteratedFDeriv ℝ 2
          (fun y : E => w ‖y‖ - v ‖y‖) x‖ := by
      simpa only [norm_iteratedFDeriv_one] using
        (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1)
          (f := fun y : E => w ‖y‖ - v ‖y‖) (x := x))
    rw [← hn, heq, fderiv_fun_sub (hfw x) (hfv x)]
    exact a.planar_hessian_difference_bound b ha hb hf hg hH hR hsource hx

theorem finite_power_shifted_planar_C2_bound
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ p q s t : ℝ,
      1 < p → 1 < q → 1 / p ≤ δ → 1 / q ≤ δ →
      |s| ≤ S → |t| ≤ S →
      ∀ a : PowerSolution p q s, ∀ b : RadialShooting.Solution t,
      ContDiff ℝ 2 (fun y : E => a.u ‖y‖ - b.u ‖y‖) ∧
      ContDiff ℝ 2 (fun y : E => a.v ‖y‖ - b.v ‖y‖) ∧
      ∀ x : E, ‖x‖ ≤ R → ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDeriv ℝ n (fun y => a.u ‖y‖ - b.u ‖y‖) x‖ +
        ‖iteratedFDeriv ℝ n (fun y => a.v ‖y‖ - b.v ‖y‖) x‖ ≤
          K * (1 / p + 1 / q + |s - t|) := by
  obtain ⟨δ₀, A, hδ₀, hA, hvalue⟩ :=
    finite_power_local_entire_bound S R hS hR
  obtain ⟨δ₁, B, hδ₁, hB, hsource⟩ :=
    finite_power_local_source_bound S R hS hR
  let L := Real.exp ((1 + Real.exp S) * R ^ 2)
  let V := A + L
  let H := B + (1 + Real.exp S) * L
  let K := V + H * (R + 5) + 1
  have hL : 0 < L := Real.exp_pos _
  have hV : 0 < V := by
    exact add_pos hA hL
  have hH : 0 < H := by
    exact add_pos hB (mul_pos (add_pos zero_lt_one (Real.exp_pos S)) hL)
  have hK : 0 < K := by
    exact add_pos (add_pos hV (mul_pos hH (by linarith))) zero_lt_one
  refine ⟨min δ₀ δ₁, K, lt_min hδ₀ hδ₁, hK, ?_⟩
  intro p q s t hp hq hpd hqd hs ht a b
  have hp₀ : 0 < p := lt_trans zero_lt_one hp
  have hq₀ : 0 < q := lt_trans zero_lt_one hq
  have hs' : s ≤ S := (le_abs_self s).trans hs
  have ht' : t ≤ S := (le_abs_self t).trans ht
  let c : RadialShooting.Solution s := globalSolution s
  let ε := 1 / p + 1 / q + |s - t|
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hεp : 1 / p + 1 / q ≤ ε := by
    dsimp [ε]
    linarith [abs_nonneg (s - t)]
  have hεs : |s - t| ≤ ε := by
    dsimp [ε]
    have hp_nonneg : 0 ≤ 1 / p := le_of_lt (one_div_pos.mpr hp₀)
    have hq_nonneg : 0 ≤ 1 / q := le_of_lt (one_div_pos.mpr hq₀)
    linarith
  have hshift (r : ℝ) (hr : r ∈ Icc 0 R) :
      |c.u r - b.u r| + |c.v r - b.v r| ≤ L * ε := by
    have hh := solution_lipschitz b c ht' hs' hr.1
    have hr2 : r ^ 2 ≤ R ^ 2 := by nlinarith [hr.1, hr.2]
    have he :
        Real.exp ((1 + Real.exp S) * r ^ 2) ≤ L := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hr2 (by positivity)
    exact hh.trans ((mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
      (by simpa [mul_comm] using
        mul_le_mul_of_nonneg_left hεs hL.le))
  have hv (r : ℝ) (hr : r ∈ Icc 0 R) :
      |a.u r - b.u r| + |a.v r - b.v r| ≤ V * ε := by
    have hh := hvalue p q s hp₀ hq₀
      (hpd.trans (min_le_left _ _)) (hqd.trans (min_le_left _ _))
      hs a c r hr
    have hc := hshift r hr
    have hh' := mul_le_mul_of_nonneg_left hεp hA.le
    have hu := abs_sub_le (a.u r) (c.u r) (b.u r)
    have hw := abs_sub_le (a.v r) (c.v r) (b.v r)
    dsimp [V]
    nlinarith
  have hsrc (r : ℝ) (hr : r ∈ Icc 0 R) :
      |(-powerSource p (a.v r)) - (-Real.exp (b.v r))| ≤ H * ε ∧
      |(-powerSource q (a.u r)) - (-Real.exp (b.u r))| ≤ H * ε := by
    have hh := hsource p q s hp₀ hq₀
      (hpd.trans (min_le_right _ _)) (hqd.trans (min_le_right _ _))
      hs a c r hr
    have hc := hshift r hr
    have heV := exp_difference_le
      (c.decrease_and_tendsto.2.2.1 r hr.1).2
      (b.decrease_and_tendsto.2.2.1 r hr.1).2
    have heU := exp_difference_le
      ((c.decrease_and_tendsto.2.2.1 r hr.1).1.trans hs')
      ((b.decrease_and_tendsto.2.2.1 r hr.1).1.trans ht')
    rw [Real.exp_zero, one_mul] at heV
    have hpB := mul_le_mul_of_nonneg_left hεp hB.le
    have hcU : |c.u r - b.u r| ≤ L * ε := by
      linarith [abs_nonneg (c.v r - b.v r)]
    have hcV : |c.v r - b.v r| ≤ L * ε := by
      linarith [abs_nonneg (c.u r - b.u r)]
    have heU' := heU.trans
      (mul_le_mul_of_nonneg_left hcU (Real.exp_pos S).le)
    have heV' := heV.trans hcV
    have hu := abs_sub_le (powerSource q (a.u r))
      (Real.exp (c.u r)) (Real.exp (b.u r))
    have hw := abs_sub_le (powerSource p (a.v r))
      (Real.exp (c.v r)) (Real.exp (b.v r))
    have hLE : 0 ≤ L * ε := mul_nonneg hL.le hε
    have hELE : 0 ≤ Real.exp S * (L * ε) := by positivity
    simp only [neg_sub_neg, abs_sub_comm]
    dsimp [H]
    constructor <;>
      nlinarith [abs_nonneg (powerSource p (a.v r) - Real.exp (c.v r)),
        abs_nonneg (powerSource q (a.u r) - Real.exp (c.u r))]
  obtain ⟨⟨M, hM⟩, ⟨N, hN⟩⟩ :=
    NonlinearFixedPoint.finitePower_source_quadratic a hp hq
  have hau : a.du 0 = 0 := by
    exact a.initial_du
  have hav : a.dv 0 = 0 := by
    exact a.initial_dv
  have hbu : b.du 0 = 0 := by
    exact b.initial_du
  have hbv : b.dv 0 = 0 := by
    exact b.initial_dv
  have ju := radial_difference_jets a.equation_u b.equation_u hau hbu
    hM b.planar_source_remainders.1 (mul_nonneg hH.le hε) hR
    (fun r hr => (hsrc r hr).1)
  have jv := radial_difference_jets a.equation_v b.equation_v hav hbv
    hN b.planar_source_remainders.2 (mul_nonneg hH.le hε) hR
    (fun r hr => (hsrc r hr).2)
  refine ⟨ju.1, jv.1, ?_⟩
  intro x hx n hn
  have hu := ju.2 x hx
  have hw := jv.2 x hx
  have hVR : 0 ≤ V * ε := mul_nonneg hV.le hε
  have hHR : 0 ≤ H * ε * R := by positivity
  have hHε : 0 ≤ H * ε := mul_nonneg hH.le hε
  have hKe : K * ε = V * ε + H * ε * R + 5 * (H * ε) + ε := by
    dsimp [K]
    ring
  interval_cases n
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (hv ‖x‖ ⟨norm_nonneg x, hx⟩).trans (by rw [hKe]; linarith)
  · rw [hKe]
    nlinarith [hu.1, hw.1]
  · rw [hKe]
    nlinarith [hu.2, hw.2]

end RadialPower
