import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter
open scoped Topology

namespace EndpointExhaustion

/-- Integer thresholds for the non-effective diagonal staircase. -/
def threshold (T : ℕ → ℝ) : ℕ → ℕ
  | 0 => max 1 (Nat.ceil (T 0))
  | n + 1 =>
      max (threshold T n + 1)
        (max ((n + 1) ^ 2) (max (Nat.ceil (T (n + 1))) (n + 1)))

theorem threshold_strictMono (T : ℕ → ℝ) :
    StrictMono (threshold T) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_of_lt_of_le (Nat.lt_succ_self (threshold T n))
    (show threshold T n + 1 ≤ threshold T (n + 1) from le_max_left _ _)

theorem stage_le_threshold (T : ℕ → ℝ) (n : ℕ) :
    n ≤ threshold T n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
      change n + 1 ≤
        max (threshold T n + 1)
          (max ((n + 1) ^ 2) (max (Nat.ceil (T (n + 1))) (n + 1)))
      exact (le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))

theorem square_le_threshold (T : ℕ → ℝ) (n : ℕ) :
    n ^ 2 ≤ threshold T n := by
  cases n with
  | zero =>
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (Nat.zero_le (threshold T 0))
  | succ n =>
      change (n + 1) ^ 2 ≤
        max (threshold T n + 1)
          (max ((n + 1) ^ 2) (max (Nat.ceil (T (n + 1))) (n + 1)))
      exact (le_max_left _ _).trans (le_max_right _ _)

theorem ceil_le_threshold (T : ℕ → ℝ) (n : ℕ) :
    Nat.ceil (T n) ≤ threshold T n := by
  cases n with
  | zero => exact le_max_right _ _
  | succ n =>
      change Nat.ceil (T (n + 1)) ≤
        max (threshold T n + 1)
          (max ((n + 1) ^ 2) (max (Nat.ceil (T (n + 1))) (n + 1)))
      exact (le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))

theorem value_le_threshold (T : ℕ → ℝ) (n : ℕ) :
    T n ≤ (threshold T n : ℝ) := by
  exact (Nat.le_ceil (T n)).trans
    (by exact_mod_cast ceil_le_threshold T n)

/-- The last eligible stage, with zero as the default stage. -/
def schedule (T : ℕ → ℝ) (p : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => (threshold T n : ℝ) ≤ p) (Nat.floor p)

theorem schedule_monotone (T : ℕ → ℝ) :
    Monotone (schedule T) := by
  classical
  intro p q hpq
  unfold schedule
  exact Nat.findGreatest_mono
    (fun _ hn => hn.trans hpq) (Nat.floor_mono hpq)

theorem stage_le_schedule (T : ℕ → ℝ) (n : ℕ) (p : ℝ)
    (hp : (threshold T n : ℝ) ≤ p) :
    n ≤ schedule T p := by
  classical
  have hn : (n : ℝ) ≤ p :=
    (show (n : ℝ) ≤ (threshold T n : ℝ) by
      exact_mod_cast stage_le_threshold T n).trans hp
  unfold schedule
  exact Nat.le_findGreatest (Nat.le_floor hn) hp

theorem schedule_threshold_le (T : ℕ → ℝ) (p : ℝ)
    (hp : (threshold T 2 : ℝ) ≤ p) :
    (threshold T (schedule T p) : ℝ) ≤ p := by
  classical
  have hn : (2 : ℝ) ≤ p :=
    (show (2 : ℝ) ≤ (threshold T 2 : ℝ) by
      exact_mod_cast stage_le_threshold T 2).trans hp
  unfold schedule
  exact Nat.findGreatest_spec
    (P := fun n => (threshold T n : ℝ) ≤ p)
    (show 2 ≤ Nat.floor p from Nat.le_floor hn) hp

theorem schedule_tendsto (T : ℕ → ℝ) :
    Tendsto (fun p : ℝ => (schedule T p : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (threshold T (Nat.ceil b) : ℝ)] with p hp
  exact (Nat.le_ceil b).trans
    (show (Nat.ceil b : ℝ) ≤ (schedule T p : ℝ) by
      exact_mod_cast stage_le_schedule T (Nat.ceil b) p hp)

theorem exists_exhaustion_schedule (T : ℕ → ℝ) :
    ∃ k : ℝ → ℕ, Monotone k ∧
      Tendsto (fun p : ℝ => (k p : ℝ)) atTop atTop ∧
      ∃ P : ℝ, 0 < P ∧ ∀ p : ℝ, P ≤ p →
        2 ≤ k p ∧ (k p : ℝ)^2 ≤ p ∧ T (k p) ≤ p := by
  refine ⟨schedule T, schedule_monotone T, schedule_tendsto T,
    (threshold T 2 : ℝ), ?_, ?_⟩
  · have h : (2 : ℝ) ≤ (threshold T 2 : ℝ) := by
      exact_mod_cast stage_le_threshold T 2
    linarith
  · intro p hp
    have hthreshold := schedule_threshold_le T p hp
    refine ⟨stage_le_schedule T 2 p hp, ?_, ?_⟩
    · have hsquare :
          (schedule T p : ℝ) ^ 2 ≤
            (threshold T (schedule T p) : ℝ) := by
        exact_mod_cast square_le_threshold T (schedule T p)
      exact hsquare.trans hthreshold
    · exact (value_le_threshold T (schedule T p)).trans hthreshold

end EndpointExhaustion
