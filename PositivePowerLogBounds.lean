import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Extend

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace PowerParameter

/-- Literal zero extension of a positive power times a logarithmic jet. -/
def positivePowerLog (b : ℕ) (x : ℝ × ℝ) : ℝ :=
  if 0<x.1 then x.1^x.2*(Real.log x.1)^b else 0

theorem positivePowerLog_nonpositive (b : ℕ) {a p : ℝ} (ha : a≤0) :
    positivePowerLog b (a,p)=0 := by simp only [positivePowerLog,not_lt.mpr ha,ite_false]

theorem log_power_absorb (b : ℕ) {a η : ℝ} (ha : 0<a) (ha1 : a≤1) (hη : 0<η) :
    a^η*|Real.log a|^b ≤ ((b:ℝ)/η)^b := by
  cases b with
  | zero =>
    simpa only [pow_zero,mul_one] using Real.rpow_le_one ha.le ha1 hη.le
  | succ n =>
    have hb : 0<((n+1:ℕ):ℝ) := by positivity
    have ht : 0<η/((n+1:ℕ):ℝ) := div_pos hη hb
    have hh := (Real.abs_log_mul_self_rpow_lt a (η/((n+1:ℕ):ℝ)) ha ha1 ht).le
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos ha _)] at hh
    have hp := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos ha _).le) hh (n+1)
    rw [mul_pow,←Real.rpow_mul_natCast ha.le,
      div_mul_cancel₀ _ (ne_of_gt hb)] at hp
    have he : 1/(η/((n+1:ℕ):ℝ))=((n+1:ℕ):ℝ)/η := by field_simp
    rw [he] at hp
    simpa only [mul_comm] using hp

/-- A fixed positive exponent margin absorbs any fixed logarithmic power,
uniformly in the variable exponent. -/
theorem positivePowerLog_bound (b : ℕ) {a p q η : ℝ}
    (ha1 : a≤1) (hη : 0<η) (hp : q+η ≤ p) :
    |positivePowerLog b (a,p)|≤((b:ℝ)/η)^b*(max a 0)^q := by
  by_cases ha : 0<a
  · rw [positivePowerLog,if_pos ha,max_eq_left ha.le,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ha _),abs_pow]
    have hpow : a^p≤a^(q+η) := Real.rpow_le_rpow_of_exponent_ge ha ha1 hp
    calc
      _ ≤ a^(q+η)*|Real.log a|^b := mul_le_mul_of_nonneg_right hpow (pow_nonneg (abs_nonneg _) _)
      _ = (a^η*|Real.log a|^b)*a^q := by rw [Real.rpow_add ha]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (log_power_absorb b ha ha1 hη) (Real.rpow_pos_of_pos ha _).le
  · rw [positivePowerLog,if_neg ha,abs_zero]
    exact mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hη.le) _)
      (Real.rpow_nonneg (le_max_right _ _) _)

theorem positivePowerLog_continuousAt_zero (b : ℕ) {p : ℝ} (hp : 0<p) :
    ContinuousAt (positivePowerLog b) (0,p) := by
  let q := p/4
  have hq : 0<q := by dsimp [q]; linarith
  let C : ℝ := ((b:ℝ)/q)^b
  have hC : 0≤C := pow_nonneg (div_nonneg (Nat.cast_nonneg _) hq.le) _
  have hc : ContinuousAt (fun x : ℝ × ℝ => C*(max x.1 0)^q) (0,p) :=
    continuousAt_const.mul ((continuous_fst.max continuous_const).continuousAt.rpow_const
      (Or.inr hq.le))
  have hlim : Tendsto (fun x : ℝ × ℝ => C*(max x.1 0)^q) (𝓝 (0,p)) (𝓝 0) := by
    simpa only [max_self,Real.zero_rpow hq.ne',mul_zero] using hc.tendsto
  have hsmall : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,p), x.1≤1 ∧ q+q ≤ x.2 := by
    have h1 : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,p), x.1<1 :=
      continuous_fst.continuousAt.eventually (Iio_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,p), q+q<x.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds (by dsimp [q]; linarith))
    filter_upwards [h1,h2] with x hx1 hx2
    exact ⟨hx1.le,hx2.le⟩
  have habs : Tendsto (fun x => |positivePowerLog b x|) (𝓝 (0,p)) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun x => abs_nonneg _)) _ hlim
    filter_upwards [hsmall] with x hx
    exact positivePowerLog_bound b hx.1 hq hx.2
  have hh : Tendsto (positivePowerLog b) (𝓝 (0,p)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  simpa only [ContinuousAt,positivePowerLog,lt_self_iff_false,ite_false] using hh

theorem positivePowerLog_continuousAt (b : ℕ) {x : ℝ × ℝ} (hp : 0<x.2) :
    ContinuousAt (positivePowerLog b) x := by
  rcases lt_trichotomy x.1 0 with ha|ha|ha
  · apply (show ContinuousAt (fun _ : ℝ × ℝ => (0:ℝ)) x from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (Iio_mem_nhds ha)] with y hy
    exact positivePowerLog_nonpositive b hy.le
  · have hz : x=(0,x.2) := Prod.ext ha rfl
    rw [hz]
    exact positivePowerLog_continuousAt_zero b hp
  · have hc : ContinuousAt (fun y : ℝ × ℝ => y.1^y.2*(Real.log y.1)^b) x :=
      (Real.continuousAt_rpow_of_ne x ha.ne').mul
        (((Real.continuousAt_log ha.ne').comp continuous_fst.continuousAt).pow b)
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds ha)] with y hy
    simp only [positivePowerLog,if_pos hy]

end PowerParameter

#print axioms PowerParameter.log_power_absorb
#print axioms PowerParameter.positivePowerLog_continuousAt
