import LinearEulerDecay
import LinearEntireSourcePower
import LinearEntireHigherModes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Filter RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

private theorem angular_source_step {s lam d C b D beta : ℝ} (sol : Solution s)
    {phi psi : ℝ → ℝ} (hm : EntireAngularMode sol lam phi psi)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hbeta : beta ≤ b+d)
    (hsource : ∀ r ≥ 1, Real.exp (sol.u r)+Real.exp (sol.v r) ≤ C*r^(-2-d))
    (hphi : ∀ r ≥ 1, |phi r| ≤ D*r^(-b))
    (hpsi : ∀ r ≥ 1, |psi r| ≤ D*r^(-b)) :
    (∀ r > 1, |deriv (deriv phi) r+deriv phi r/r-lam*phi r/r^2| ≤
      (C*D)*r^(-beta-2)) ∧
    (∀ r > 1, |deriv (deriv psi) r+deriv psi r/r-lam*psi r/r^2| ≤
      (C*D)*r^(-beta-2)) := by
  have bound (r : ℝ) (hr : 1 < r) (a z : ℝ)
      (ha : 0 ≤ a) (ha' : a ≤ C*r^(-2-d)) (hz : |z| ≤ D*r^(-b)) :
      a*|z| ≤ (C*D)*r^(-beta-2) := by
    have hp : 0 < r := zero_lt_one.trans hr
    calc
      a*|z| ≤ (C*r^(-2-d))*(D*r^(-b)) :=
        mul_le_mul ha' hz (abs_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hp.le _))
      _ = (C*D)*r^(-2-d-b) := by
        rw [show -2-d-b=(-2-d)+(-b) by ring,Real.rpow_add hp]
        ring
      _ ≤ (C*D)*r^(-beta-2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hr.le (by linarith)) (mul_nonneg hC hD)
  constructor
  · intro r hr
    have he := hm.equation_phi r (zero_lt_one.trans hr)
    have hz : deriv (deriv phi) r+deriv phi r/r-lam*phi r/r^2 =
        -(Real.exp (sol.v r)*psi r) := by linarith
    rw [hz,abs_neg,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact bound r hr _ _ (Real.exp_pos _).le
      (by linarith [hsource r hr.le,Real.exp_pos (sol.u r)]) (hpsi r hr.le)
  · intro r hr
    have he := hm.equation_psi r (zero_lt_one.trans hr)
    have hz : deriv (deriv psi) r+deriv psi r/r-lam*psi r/r^2 =
        -(Real.exp (sol.u r)*phi r) := by linarith
    rw [hz,abs_neg,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact bound r hr _ _ (Real.exp_pos _).le
      (by linarith [hsource r hr.le,Real.exp_pos (sol.v r)]) (hphi r hr.le)

/-- Finite iteration of the genuine scalar Euler estimate upgrades mere
boundedness to a decay exponent strictly above one. No mode decay is assumed. -/
theorem bounded_higher_mode_power_decay {s lam : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {phi psi : ℝ → ℝ}
    (hm : EntireAngularMode sol lam phi psi) (hlam : 4 ≤ lam)
    (hb : ∃ M : ℝ, ∀ r ≥ 1, |phi r| ≤ M ∧ |psi r| ≤ M) :
    ∃ D : ℝ, 0 < D ∧ ∀ r ≥ 1,
      |phi r| ≤ D*r^(-(3/2:ℝ)) ∧ |psi r| ≤ D*r^(-(3/2:ℝ)) := by
  obtain ⟨d,C,hd,hC,hsource⟩ := entire_source_superquadratic_decay sol hfin
  obtain ⟨M,hM⟩ := hb
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 le_rfl).1
  have steps : ∀ n : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ r ≥ 1,
      |phi r| ≤ D*r^(-min ((n:ℝ)*d) (3/2)) ∧
      |psi r| ≤ D*r^(-min ((n:ℝ)*d) (3/2)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨M+1,by linarith,fun r hr => ?_⟩
      norm_num only [Nat.cast_zero,zero_mul,min_eq_left (by norm_num : (0:ℝ)≤3/2),
        neg_zero,Real.rpow_zero,mul_one]
      exact ⟨by linarith [(hM r hr).1],by linarith [(hM r hr).2]⟩
    | succ n ih =>
      obtain ⟨D,hD,hDb⟩ := ih
      let b := min ((n:ℝ)*d) (3/2)
      let beta := min (((n+1:ℕ):ℝ)*d) (3/2)
      have hbeta : 0 < beta := by
        dsimp [beta]
        exact lt_min (mul_pos (by positivity) hd) (by norm_num)
      have hbetaup : beta ≤ 3/2 := min_le_right _ _
      have hbetal : beta^2 < lam := by nlinarith
      have hstep : beta ≤ b+d := by
        dsimp [b,beta]
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        by_cases hn : (n:ℝ)*d ≤ 3/2
        · rw [min_eq_left hn]
          exact min_le_left _ _
        · rw [min_eq_right (le_of_not_ge hn)]
          exact (min_le_right _ _).trans (by linarith)
      have hs := angular_source_step sol hm hC.le hD.le hstep hsource
        (fun r hr => (hDb r hr).1) (fun r hr => (hDb r hr).2)
      obtain ⟨A,hA,hAb⟩ := bounded_euler_power_decay hbeta hbetal
        (mul_nonneg hC.le hD.le) hM0
        (fun r hr => hm.smooth_phi r (zero_lt_one.trans_le hr))
        (fun r hr => (hM r hr).1) hs.1
      obtain ⟨B,hB,hBb⟩ := bounded_euler_power_decay hbeta hbetal
        (mul_nonneg hC.le hD.le) hM0
        (fun r hr => hm.smooth_psi r (zero_lt_one.trans_le hr))
        (fun r hr => (hM r hr).2) hs.2
      refine ⟨A+B,add_pos hA hB,fun r hr => ?_⟩
      have hp := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) (-beta)).le
      exact ⟨(hAb r hr).trans (mul_le_mul_of_nonneg_right (by linarith) hp),
        (hBb r hr).trans (mul_le_mul_of_nonneg_right (by linarith) hp)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((3/2:ℝ)/d)
  have hn' : 3/2 ≤ (n:ℝ)*d := (div_lt_iff₀ hd).mp hn |>.le
  obtain ⟨D,hD,hDb⟩ := steps n
  refine ⟨D,hD,?_⟩
  simpa only [min_eq_right hn'] using hDb

theorem bounded_higher_mode_infinity {s lam : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {phi psi : ℝ → ℝ}
    (hm : EntireAngularMode sol lam phi psi) (hlam : 4 ≤ lam)
    (hb : ∃ M : ℝ, ∀ r ≥ 1, |phi r| ≤ M ∧ |psi r| ≤ M) :
    Tendsto (fun r => r*phi r) atTop (𝓝 0) ∧
    Tendsto (fun r => r*psi r) atTop (𝓝 0) := by
  obtain ⟨D,hD,hDb⟩ := bounded_higher_mode_power_decay sol hfin hm hlam hb
  have ht : Tendsto (fun r : ℝ => D*r^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).const_mul D
  have bound (f : ℝ → ℝ) (hf : ∀ r ≥ 1, |f r| ≤ D*r^(-(3/2:ℝ))) :
      Tendsto (fun r => r*f r) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (zero_lt_one.trans_le hr)]
    calc
      r*|f r| ≤ r*(D*r^(-(3/2:ℝ))) :=
        mul_le_mul_of_nonneg_left (hf r hr) (zero_le_one.trans hr)
      _ = D*r^(-(1/2:ℝ)) := by
        have hp := Real.rpow_add (zero_lt_one.trans_le hr) (1:ℝ) (-(3/2:ℝ))
        norm_num only [Real.rpow_one,show (1:ℝ)-(3/2)=-(1/2) by norm_num] at hp
        rw [show r*(D*r^(-(3/2:ℝ)))=D*(r*r^(-(3/2:ℝ))) by ring,←hp]
  exact ⟨bound phi (fun r hr => (hDb r hr).1),bound psi (fun r hr => (hDb r hr).2)⟩

end RadialPower.LinearInverse
