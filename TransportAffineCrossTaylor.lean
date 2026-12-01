import TransportAffineJetContinuity
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.Transport

theorem affine_cross_two_jet_taylor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (D : E → ℝ) (hD : ContDiff ℝ 2 D)
    (b : ℝ → ℝ) (q : ℝ → ℝ × E) (v : ℝ)
    (hb0 : b 0 = 0) (hq0 : q 0 = (1, 0))
    (hb : HasDerivAt b v 0) (hq : ContinuousAt q 0) :
    ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDeriv ℝ n
          (fun y => b t * D ((q t).1 • y + (q t).2) - t * v * D y) x‖
          ≤ ε * |t| := by
  intro K hK ε hε
  have hrem :
      (fun t : ℝ => b t - t * v) =o[𝓝 (0 : ℝ)] (fun t => t) := by
    simpa [hb0, smul_eq_mul, mul_comm] using hb.hasFDerivAt.isLittleO
  have hbnd : ∀ᶠ t in 𝓝 (0 : ℝ),
      |b t| ≤ (|v| + 1) * |t| := by
    filter_upwards [hrem.bound (by norm_num : (0 : ℝ) < 1)] with t ht
    have hr : |b t - t * v| ≤ |t| := by
      simpa only [Real.norm_eq_abs, one_mul] using ht
    calc
      |b t| = |(b t - t * v) + t * v| := by congr 1; ring
      _ ≤ |b t - t * v| + |t * v| := abs_add_le _ _
      _ ≤ |t| + |t| * |v| := by
        rw [abs_mul]
        exact add_le_add hr le_rfl
      _ = (|v| + 1) * |t| := by ring
  have hEach : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ x ∈ K,
        ‖iteratedFDeriv ℝ i.val
          (fun y => b t * D ((q t).1 • y + (q t).2) - t * v * D y) x‖
          ≤ ε * |t| := by
    intro i
    have hn : i.val ≤ 2 := by omega
    have hcont : Continuous (iteratedFDeriv ℝ i.val D) :=
      hD.continuous_iteratedFDeriv (by exact_mod_cast hn)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    let M : ℝ := max C 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hCM : C ≤ M := le_max_left C 1
    have hv : 0 < |v| + 1 := by positivity
    have hr : ∀ᶠ t in 𝓝 (0 : ℝ),
        |b t - t * v| ≤ (ε / (2 * M)) * |t| := by
      simpa only [Real.norm_eq_abs] using
        hrem.bound (div_pos hε (mul_pos (by norm_num) hM))
    have hu : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K,
        ‖iteratedFDeriv ℝ i.val
            (fun y => D ((q t).1 • y + (q t).2)) x -
          iteratedFDeriv ℝ i.val D x‖
          < ε / (2 * (|v| + 1)) := by
      have ha := affine_jet_uniform_continuity D hD hK
        (1, (0 : E)) i.val hn
        (ε / (2 * (|v| + 1)))
        (div_pos hε (mul_pos (by norm_num) hv))
      have hqt : Tendsto q (𝓝 (0 : ℝ)) (𝓝 (1, (0 : E))) := by
        simpa only [hq0] using hq.tendsto
      simpa only [one_smul, add_zero] using hqt.eventually ha
    filter_upwards [hbnd, hr, hu] with t hbt hrt hut
    intro x hx
    have hfd : ContDiffAt ℝ i.val D x :=
      (hD.of_le (by exact_mod_cast hn)).contDiffAt
    have hfa : ContDiffAt ℝ i.val
        (fun y => D ((q t).1 • y + (q t).2)) x :=
      ((hD.comp
        ((contDiff_const.smul contDiff_id).add contDiff_const)).of_le
          (by exact_mod_cast hn)).contDiffAt
    have hf : ContDiffAt ℝ i.val
        (b t • (fun y => D ((q t).1 • y + (q t).2))) x := by
      change ContDiffAt ℝ i.val
        (fun y => b t • D ((q t).1 • y + (q t).2)) x
      exact hfa.const_smul (b t)
    have hg : ContDiffAt ℝ i.val ((t * v) • D) x := by
      change ContDiffAt ℝ i.val (fun y => (t * v) • D y) x
      exact hfd.const_smul (t * v)
    have hj :
        iteratedFDeriv ℝ i.val
            (fun y => b t * D ((q t).1 • y + (q t).2) -
              t * v * D y) x =
          (b t - t * v) • iteratedFDeriv ℝ i.val D x +
            b t •
              (iteratedFDeriv ℝ i.val
                  (fun y => D ((q t).1 • y + (q t).2)) x -
                iteratedFDeriv ℝ i.val D x) := by
      change iteratedFDeriv ℝ i.val
        (b t • (fun y => D ((q t).1 • y + (q t).2)) -
          (t * v) • D) x = _
      rw [iteratedFDeriv_sub_apply hf hg]
      simp only [iteratedFDeriv_const_smul_apply, hfa, hfd]
      module
    have hDx : ‖iteratedFDeriv ℝ i.val D x‖ ≤ M :=
      (hC x hx).trans hCM
    have hfirst :
        |b t - t * v| * ‖iteratedFDeriv ℝ i.val D x‖
          ≤ (ε / 2) * |t| := by
      calc
        _ ≤ ((ε / (2 * M)) * |t|) * M :=
          mul_le_mul hrt hDx (norm_nonneg _) (by positivity)
        _ = (ε / 2) * |t| := by
          field_simp
    have hsecond :
        |b t| *
          ‖iteratedFDeriv ℝ i.val
              (fun y => D ((q t).1 • y + (q t).2)) x -
            iteratedFDeriv ℝ i.val D x‖
          ≤ (ε / 2) * |t| := by
      calc
        _ ≤ ((|v| + 1) * |t|) * (ε / (2 * (|v| + 1))) :=
          mul_le_mul hbt (hut x hx).le (norm_nonneg _) (by positivity)
        _ = (ε / 2) * |t| := by
          field_simp
    rw [hj]
    calc
      _ ≤
          ‖(b t - t * v) • iteratedFDeriv ℝ i.val D x‖ +
            ‖b t •
              (iteratedFDeriv ℝ i.val
                  (fun y => D ((q t).1 • y + (q t).2)) x -
                iteratedFDeriv ℝ i.val D x)‖ :=
        norm_add_le _ _
      _ ≤ (ε / 2) * |t| + (ε / 2) * |t| := by
        simpa only [norm_smul, Real.norm_eq_abs] using
          add_le_add hfirst hsecond
      _ = ε * |t| := by ring
  filter_upwards [Filter.eventually_all.mpr hEach] with t ht
  intro x hx n hn
  exact ht ⟨n, by omega⟩ x hx

end RadialPower.Transport
