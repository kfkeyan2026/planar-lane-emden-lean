import FiniteExpansionEvenTaylor
import PowerNearCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A quantitative even Taylor estimate retaining a prescribed fourth-
derivative bound. This lets the bound depend on an integration variable. -/
theorem locally_even_sqrt_remainder_bound {f : ℝ → E} {b C : ℝ}
    (hb : 0 < b) (hf : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 4 f t)
    (he : (fun t => f (-t)) =ᶠ[𝓝 0] f)
    (hC : ∀ t ∈ Icc 0 b, ‖iteratedDeriv 4 f t‖ ≤ C)
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 (b^2)) :
    ‖f (Real.sqrt ρ)-f 0-ρ • ((1/2:ℝ) • iteratedDeriv 2 f 0)‖ ≤ C*ρ^2/6 := by
  have ht : Real.sqrt ρ ∈ Icc 0 b :=
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff).mpr ⟨hb.le,hρ.2⟩⟩
  have hid (n : ℕ) (hn : n ≤ 4) (t : ℝ) (ht : t ∈ Icc 0 b) :
      iteratedDerivWithin n f (Icc 0 b) t=iteratedDeriv n f t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
      ((hf t ht).of_le (by exact_mod_cast hn)) ht
  have hodd1 := locally_even_odd_iteratedDeriv_zero he (by decide : Odd 1)
  have hodd3 := locally_even_odd_iteratedDeriv_zero he (by decide : Odd 3)
  have hpoly (t : ℝ) : taylorWithinEval f 3 (Icc 0 b) 0 t=
      f 0+t^2 • ((1/2:ℝ) • iteratedDeriv 2 f 0) := by
    norm_num [taylorWithinEval_succ,taylor_within_zero_eval,
      hid 1 (by omega) 0 ⟨le_rfl,hb.le⟩,
      hid 2 (by omega) 0 ⟨le_rfl,hb.le⟩,
      hid 3 (by omega) 0 ⟨le_rfl,hb.le⟩,hodd1,hodd3,smul_smul,mul_comm]
  have hh := taylor_mean_remainder_bound (n := 3) hb.le
    (fun t ht => (hf t ht).contDiffWithinAt) ht
    (fun t ht => by rw [hid 4 le_rfl t ht]; exact hC t ht)
  rw [hpoly,sub_zero,show (Real.sqrt ρ)^4=ρ^2 by nlinarith [Real.sq_sqrt hρ.1],
    Real.sq_sqrt hρ.1] at hh
  have heq : f (Real.sqrt ρ)-(f 0+ρ • ((1/2:ℝ) • iteratedDeriv 2 f 0))=
      f (Real.sqrt ρ)-f 0-ρ • ((1/2:ℝ) • iteratedDeriv 2 f 0) := by abel
  simpa only [heq,show (3:ℕ).factorial=6 by decide,Nat.cast_ofNat] using hh

/-- A finite-order smooth local map has one neighborhood and one constant
controlling all its positive-order jets, with the range in a prescribed ball. -/
theorem local_finite_jet_bounds {γ : E → H} {N : ℕ} {ε : ℝ}
    (hγ : ContDiffAt ℝ N γ 0) (hzero : γ 0=0) (hε : 0 < ε) :
    ∃ b D : ℝ, 0 < b ∧ 1 ≤ D ∧ ∀ x, ‖x‖ ≤ b →
      ContDiffAt ℝ N γ x ∧ ‖γ x‖ < ε ∧
      ∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i γ x‖ ≤ D^i := by
  classical
  let D := 1+∑ i ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ i γ 0‖
  have hD : 1 ≤ D := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (N+1)) =>
      norm_nonneg (iteratedFDeriv ℝ i γ 0))
    dsimp [D]
    linarith
  have hji (i : ℕ) (hi : i ≤ N) :
      ∀ᶠ x in 𝓝 (0:E), ‖iteratedFDeriv ℝ i γ x‖ < ‖iteratedFDeriv ℝ i γ 0‖+1 :=
    ((hγ.continuousAt_iteratedFDeriv (by exact_mod_cast hi)).norm).eventually
      (Iio_mem_nhds (by linarith))
  have hj : ∀ᶠ x in 𝓝 (0:E), ∀ i ∈ Finset.range (N+1),
      ‖iteratedFDeriv ℝ i γ x‖ < ‖iteratedFDeriv ℝ i γ 0‖+1 := by
    exact (Finset.eventually_all _).mpr (fun i hi => hji i (by simpa using hi))
  have hr : ∀ᶠ x in 𝓝 (0:E), ‖γ x‖ < ε := by
    have hh := hγ.continuousAt.norm.eventually (Iio_mem_nhds (by simpa [hzero] using hε))
    exact hh
  obtain ⟨r,hr0,hball⟩ := Metric.mem_nhds_iff.mp
    ((hγ.eventually (by simp)).and (hr.and hj))
  refine ⟨r/2,D,half_pos hr0,hD,?_⟩
  intro x hx
  have hxr : x ∈ Metric.ball (0:E) r := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  obtain ⟨hc,hrange,hjets⟩ := hball hxr
  refine ⟨hc,hrange,?_⟩
  intro i hi hin
  have him : i ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
  have hsum := Finset.single_le_sum
    (fun j (_ : j ∈ Finset.range (N+1)) => norm_nonneg (iteratedFDeriv ℝ j γ 0)) him
  have hjD : ‖iteratedFDeriv ℝ i γ x‖ ≤ D := by
    have hh := hjets i him
    dsimp [D]
    linarith
  exact hjD.trans (le_self_pow₀ hD (by omega))

end RadialPower

#print axioms RadialPower.locally_even_sqrt_remainder_bound
#print axioms RadialPower.local_finite_jet_bounds
