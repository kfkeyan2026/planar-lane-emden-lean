import TransportAffineJetContinuity

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.Transport

theorem affine_error_two_jet_taylor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (R : ℝ → E → ℝ) (hR : ∀ h, ContDiff ℝ 2 (R h))
    (hT : ∀ K : Set E, IsCompact K →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ n : ℕ, n ≤ 2 →
          ‖iteratedFDeriv ℝ n (R h) x‖ ≤ ε * |h|)
    (a σ : ℝ → ℝ) (q : ℝ → ℝ × E) (σ' : ℝ)
    (hs0 : σ 0 = 0) (hs : HasDerivAt σ σ' 0)
    (ha : ContinuousAt a 0) (hq : ContinuousAt q 0) :
    ∀ K : Set E, IsCompact K →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ n : ℕ, n ≤ 2 →
          ‖iteratedFDeriv ℝ n
            (fun y => a t * R (σ t) ((q t).1 • y + (q t).2)) x‖
            ≤ ε * |t| := by
  intro K hK ε hε
  let A : ℝ := |a 0| + 1
  let B : ℝ := |(q 0).1| + 1
  let C : ℝ := ‖(q 0).2‖ + 1
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have haB : ∀ᶠ t in 𝓝 (0 : ℝ), |a t| ≤ A := by
    have he := ha.norm.eventually
      (isOpen_Iio.mem_nhds
        (show ‖a 0‖ < A by simp [A, Real.norm_eq_abs]))
    filter_upwards [he] with t ht
    exact le_of_lt (by simpa only [Real.norm_eq_abs] using ht)
  have hqB : ∀ᶠ t in 𝓝 (0 : ℝ), |(q t).1| ≤ B := by
    have he := hq.fst.norm.eventually
      (isOpen_Iio.mem_nhds
        (show ‖(q 0).1‖ < B by simp [B, Real.norm_eq_abs]))
    filter_upwards [he] with t ht
    exact le_of_lt (by simpa only [Real.norm_eq_abs] using ht)
  have hqC : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(q t).2‖ ≤ C := by
    have he := hq.snd.norm.eventually
      (isOpen_Iio.mem_nhds
        (show ‖(q 0).2‖ < C by simp [C]))
    filter_upwards [he] with t ht
    exact le_of_lt ht
  obtain ⟨M, hM, hKM⟩ :=
    hK.isBounded.subset_closedBall_lt (0 : ℝ) (0 : E)
  have hxM : ∀ x ∈ K, ‖x‖ ≤ M := by
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hKM hx
  let L : Set E := Metric.closedBall (0 : E) (B * M + C)
  have hL : IsCompact L := isCompact_closedBall _ _
  obtain ⟨Mσ, hMσ, hσO⟩ := hs.isBigO_sub.exists_pos
  have hσB : ∀ᶠ t in 𝓝 (0 : ℝ), |σ t| ≤ Mσ * |t| := by
    simpa only [hs0, sub_zero, Real.norm_eq_abs] using hσO.bound
  let D : ℝ := A * (B + 1) ^ 2
  have hD : 0 < D := by
    dsimp [D]
    positivity
  let δ : ℝ := ε / (D * Mσ)
  have hδ : 0 < δ := div_pos hε (mul_pos hD hMσ)
  have herror :
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ L, ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDeriv ℝ n (R (σ t)) z‖ ≤ δ * |σ t| := by
    have hstend : Tendsto σ (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [hs0] using hs.continuousAt.tendsto
    exact hstend.eventually (hT L hL δ hδ)
  filter_upwards [haB, hqB, hqC, hσB, herror] with
    t hat hbt hct hst het
  intro x hx n hn
  have hTx : (q t).1 • x + (q t).2 ∈ L := by
    change dist ((q t).1 • x + (q t).2) (0 : E) ≤ B * M + C
    rw [dist_zero_right]
    calc
      ‖(q t).1 • x + (q t).2‖
          ≤ ‖(q t).1 • x‖ + ‖(q t).2‖ := norm_add_le _ _
      _ = |(q t).1| * ‖x‖ + ‖(q t).2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ B * M + C := by
        exact add_le_add
          (mul_le_mul hbt (hxM x hx) (norm_nonneg x) hB.le) hct
  have hp2 : |(q t).1| ^ 2 ≤ B ^ 2 := by
    have hh : 0 ≤ (B - |(q t).1|) * (B + |(q t).1|) :=
      mul_nonneg (sub_nonneg.mpr hbt) (by positivity)
    nlinarith
  have hp : |(q t).1| ^ n ≤ (B + 1) ^ 2 := by
    interval_cases n
    · simp only [pow_zero]
      nlinarith [sq_nonneg B]
    · simp only [pow_one]
      nlinarith [sq_nonneg B]
    · nlinarith
  have hfactor : |a t| * |(q t).1| ^ n ≤ D := by
    exact mul_le_mul hat hp (pow_nonneg (abs_nonneg _) _) hA.le
  have hfaff :
      ContDiff ℝ 2
        (fun y : E => R (σ t) ((q t).1 • y + (q t).2)) :=
    (hR (σ t)).comp
      ((contDiff_id.const_smul (q t).1).add contDiff_const)
  have hfn :
      ContDiffAt ℝ n
        (fun y : E => R (σ t) ((q t).1 • y + (q t).2)) x :=
    (hfaff.of_le (by exact_mod_cast hn)).contDiffAt
  have hjet :
      iteratedFDeriv ℝ n
          (fun y => a t * R (σ t) ((q t).1 • y + (q t).2)) x =
        a t • ((q t).1 ^ n •
          iteratedFDeriv ℝ n (R (σ t))
            ((q t).1 • x + (q t).2)) := by
    change iteratedFDeriv ℝ n
        (fun y => a t • R (σ t) ((q t).1 • y + (q t).2)) x = _
    rw [iteratedFDeriv_const_smul_apply' hfn]
    rw [affine_iteratedFDeriv
      (R (σ t)) (hR (σ t)) (q t).1 (q t).2 x n hn]
  rw [hjet, norm_smul, norm_smul, norm_pow, Real.norm_eq_abs,
    Real.norm_eq_abs]
  calc
    |a t| * (|(q t).1| ^ n *
        ‖iteratedFDeriv ℝ n (R (σ t))
          ((q t).1 • x + (q t).2)‖)
        = (|a t| * |(q t).1| ^ n) *
          ‖iteratedFDeriv ℝ n (R (σ t))
            ((q t).1 • x + (q t).2)‖ := by ring
    _ ≤ D * (δ * |σ t|) :=
      mul_le_mul hfactor (het _ hTx n hn) (norm_nonneg _) hD.le
    _ ≤ D * (δ * (Mσ * |t|)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hst hδ.le) hD.le
    _ = ε * |t| := by
      dsimp [δ]
      field_simp

end RadialPower.Transport
