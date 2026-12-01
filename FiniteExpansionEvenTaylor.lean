import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem locally_even_odd_iteratedDeriv_zero {f : ℝ → E}
    (he : (fun t => f (-t)) =ᶠ[𝓝 0] f) {n : ℕ} (hn : Odd n) :
    iteratedDeriv n f 0=0 := by
  have hh := he.iteratedDeriv_eq n
  rw [iteratedDeriv_comp_neg,neg_zero,hn.neg_one_pow,neg_one_smul] at hh
  have htwo : (2:ℝ) • iteratedDeriv n f 0=0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp hh
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- A locally even C4 Banach-valued function has a genuine quadratic
remainder in the nonnegative variable rho=t^2. The coefficient is the actual
second derivative, not an independently stipulated corrector. -/
theorem locally_even_sqrt_quadratic_remainder {f : ℝ → E}
    (hf : ContDiffAt ℝ 4 f 0) (he : (fun t => f (-t)) =ᶠ[𝓝 0] f) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 δ,
      ‖f (Real.sqrt ρ)-f 0-ρ • ((1/2:ℝ) • iteratedDeriv 2 f 0)‖ ≤ C*ρ^2 := by
  obtain ⟨u,hu,hfu⟩ := hf.contDiffOn (m := 4) le_rfl (by norm_num)
  obtain ⟨r,hr,hru⟩ := Metric.mem_nhds_iff.mp hu
  let b := r/2
  have hb : 0 < b := half_pos hr
  have hI : Icc (0:ℝ) b ⊆ u := by
    intro t ht
    apply hru
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by dsimp [b]; linarith)
  have hfc : ContDiffOn ℝ (3+1) f (Icc 0 b) := hfu.mono hI
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n := 3) hb.le hfc
  have hodd1 := locally_even_odd_iteratedDeriv_zero he (by decide : Odd 1)
  have hodd3 := locally_even_odd_iteratedDeriv_zero he (by decide : Odd 3)
  have hid (n : ℕ) (hn : n ≤ 4) :
      iteratedDerivWithin n f (Icc 0 b) 0=iteratedDeriv n f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
      (hf.of_le (by exact_mod_cast hn)) ⟨le_rfl,hb.le⟩
  have hpoly (t : ℝ) : taylorWithinEval f 3 (Icc 0 b) 0 t=
      f 0+t^2 • ((1/2:ℝ) • iteratedDeriv 2 f 0) := by
    norm_num [taylorWithinEval_succ,taylor_within_zero_eval,hid 1 (by omega),
      hid 2 (by omega),hid 3 (by omega),hodd1,hodd3,smul_smul,mul_comm]
  refine ⟨b^2,max C 0+1,sq_pos_of_pos hb,by positivity,?_⟩
  intro ρ hρ
  have ht : Real.sqrt ρ ∈ Icc 0 b :=
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff).mpr ⟨hb.le,hρ.2⟩⟩
  have hh := hC (Real.sqrt ρ) ht
  rw [hpoly,sub_zero,show (Real.sqrt ρ)^4=ρ^2 by nlinarith [Real.sq_sqrt hρ.1],
    Real.sq_sqrt hρ.1] at hh
  have heq : f (Real.sqrt ρ)-(f 0+ρ • ((1/2:ℝ) • iteratedDeriv 2 f 0))=
      f (Real.sqrt ρ)-f 0-ρ • ((1/2:ℝ) • iteratedDeriv 2 f 0) := by abel
  rw [heq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg ρ))

end RadialPower

#print axioms RadialPower.locally_even_odd_iteratedDeriv_zero
#print axioms RadialPower.locally_even_sqrt_quadratic_remainder
