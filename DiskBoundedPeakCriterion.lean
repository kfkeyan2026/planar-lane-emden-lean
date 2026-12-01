import DiskBoundedPeakBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarPDE.DiskAllPath

/-- Both true center maxima are bounded exactly under the logarithmic
criterion. Ordering may change at every index; finite initial segments of
arbitrary real exponent paths are absorbed, without changing the path. -/
theorem actual_disk_bounded_peaks_iff (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n)) :
    (BddAbove (range (fun n => (S n).u 0)) ∧
      BddAbove (range (fun n => (S n).v 0))) ↔
      (fun n => Real.log (max (p n) (q n))) =O[atTop]
        (fun n => min (p n) (q n)) := by
  constructor
  · rintro ⟨⟨B,hB⟩,⟨D,hD⟩⟩
    obtain ⟨K,hK,hLower⟩ := actual_disk_log_peak_lower
    apply Asymptotics.IsBigO.of_bound (K*max B D)
    filter_upwards [hp.eventually_ge_atTop 2,hq.eventually_ge_atTop 2] with n hpn hqn
    have hm : 0 < min (p n) (q n) := by simp only [lt_min_iff]; constructor <;> linarith
    have hx : 1 < max (p n) (q n) := lt_of_lt_of_le (by linarith : 1 < p n) (le_max_left _ _)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.log_pos hx),abs_of_pos hm]
    rcases le_total (p n) (q n) with horder | horder
    · rw [max_eq_right horder,min_eq_left horder]
      have hh := hLower (p n) (q n) hpn hqn (S n)
      have hb : (S n).v 0 ≤ max B D := (hD (mem_range_self n)).trans (le_max_right _ _)
      exact (div_le_iff₀ (by linarith : 0 < p n)).mp
        (hh.trans (mul_le_mul_of_nonneg_left hb hK.le))
    · rw [max_eq_left horder,min_eq_right horder]
      have hh := hLower (q n) (p n) hqn hpn (S n).exchange
      have hb : (S n).u 0 ≤ max B D := (hB (mem_range_self n)).trans (le_max_left _ _)
      exact (div_le_iff₀ (by linarith : 0 < q n)).mp
        (hh.trans (mul_le_mul_of_nonneg_left hb hK.le))
  · intro hO
    obtain ⟨c,C,hc,hcC,hUpper⟩ := actual_disk_uniform_peak_bounds
    have hC : 0 < C := hc.trans hcC
    obtain ⟨A,_hA,hA⟩ := hO.exists_pos
    have hev : ∀ᶠ n in atTop, max ((S n).u 0) ((S n).v 0) ≤ C*(1+A) := by
      filter_upwards [hp.eventually_ge_atTop 2,hq.eventually_ge_atTop 2,hA.bound]
        with n hpn hqn han
      have hm : 0 < min (p n) (q n) := by simp only [lt_min_iff]; constructor <;> linarith
      have hx : 1 < max (p n) (q n) := lt_of_lt_of_le (by linarith : 1 < p n) (le_max_left _ _)
      have hlog : 0 < Real.log (max (p n) (q n)) := Real.log_pos hx
      have hlogA : Real.log (max (p n) (q n)) ≤ A*min (p n) (q n) := by
        simpa only [Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos hm] using han
      have hdiv : Real.log (max (p n) (q n))/min (p n) (q n) ≤ A :=
        (div_le_iff₀ hm).mpr hlogA
      have hA0 : 0 ≤ A := (div_nonneg hlog.le hm.le).trans hdiv
      have hCB : C ≤ C*(1+A) := by nlinarith
      rcases le_total (p n) (q n) with horder | horder
      · have hu := hUpper (p n) (q n) hpn horder (S n)
        rw [max_eq_right horder,min_eq_left horder] at hdiv
        exact max_le (hu.1.2.trans hCB) (hu.2.2.trans
          (mul_le_mul_of_nonneg_left (by linarith : 1+Real.log (q n)/p n ≤ 1+A) hC.le))
      · have hu := hUpper (q n) (p n) hqn horder (S n).exchange
        rw [max_eq_left horder,min_eq_right horder] at hdiv
        exact max_le (hu.2.2.trans
          (mul_le_mul_of_nonneg_left (by linarith : 1+Real.log (p n)/q n ≤ 1+A) hC.le))
          (hu.1.2.trans hCB)
    have hb : atTop.IsBoundedUnder (· ≤ ·) (fun n => max ((S n).u 0) ((S n).v 0)) :=
      ⟨C*(1+A),hev⟩
    obtain ⟨B,hB⟩ := hb.bddAbove_range
    constructor
    · refine ⟨B,?_⟩
      rintro x ⟨n,rfl⟩
      exact (le_max_left _ _).trans (hB (mem_range_self n))
    · refine ⟨B,?_⟩
      rintro x ⟨n,rfl⟩
      exact (le_max_right _ _).trans (hB (mem_range_self n))

end PlanarPDE.DiskAllPath
