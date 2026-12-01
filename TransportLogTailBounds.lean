import TransportLogTailRadial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

/-- Actual radial derivatives through order two of the logarithmic tail
of any continuous power-decaying source. This also applies to genuine
parameter derivatives of the source after their integral identity is proved. -/
theorem negativeLogTail_uniform_two_jet {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 ≤ D → ∀ f : ℝ → ℝ,
      ContinuousOn f (Ici 1) → (∀ t ≥ 1, |f t| ≤ D*t^(-m)) →
      ContDiffOn ℝ 2 (negativeLogTail f) (Ioi 1) ∧
      ∀ r > 1, ∀ j : ℕ, j ≤ 2 →
        |iteratedDeriv j (negativeLogTail f) r| ≤ C*D*r^(2-m-(j:ℝ)) := by
  obtain ⟨A,hA,htail⟩ := RadialShooting.tail_banach_power_bounds (E:=ℝ) hm
  refine ⟨A+1,by positivity,?_⟩
  intro D hD f hc hb
  have htailr (r : ℝ) (hr : 1 ≤ r) := htail D hD f r hr
    ((hc.mono (fun t ht => hr.trans ht.le)).aestronglyMeasurable measurableSet_Ioi)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hb t (hr.trans ht.le))
  have hbase := htailr 1 le_rfl
  simp only [smul_eq_mul,div_one] at hbase
  have hi := hbase.2.1
  have hj := hbase.1
  have hc' : ContinuousOn f (Ioi 1) := hc.mono Ioi_subset_Ici_self
  refine ⟨negativeLogTail_contDiffOn_two (by norm_num) hc' hi hj,?_⟩
  intro r hr j hj2
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hdata := htailr r hr.le
  simp only [smul_eq_mul,Real.norm_eq_abs] at hdata
  have hval : |negativeLogTail f r| ≤ A*D*r^(2-m) := by
    simpa only [negativeLogTail,abs_neg] using hdata.2.2.1
  have hmass : |massTail f r| ≤ A*D*r^(2-m) := hdata.2.2.2
  have hfirst : |deriv (negativeLogTail f) r| ≤ A*D*r^(1-m) := by
    rw [(negativeLogTail_hasDerivAt (by norm_num) hc' hi hj hr).deriv,
      abs_div,abs_of_pos hr0]
    calc
      _ ≤ A*D*r^(2-m)/r := div_le_div_of_nonneg_right hmass hr0.le
      _ = _ := by
        rw [show 1-m=(2-m)-1 by ring,Real.rpow_sub_one hr0.ne']
        ring
  have hmass2 : |massTail f r|/r^2 ≤ A*D*r^(-m) := by
    calc
      _ ≤ (A*D*r^(2-m))/r^2 := div_le_div_of_nonneg_right hmass (sq_nonneg r)
      _ = _ := by
        have he : r^(2-m)/r^2 = r^(-m) := by
          calc
            _ = r^((2-m)-(2:ℝ)) := by rw [Real.rpow_sub hr0 (2-m) 2,Real.rpow_two]
            _ = _ := by congr 1; ring
        calc
          _ = A*D*(r^(2-m)/r^2) := by ring
          _ = _ := by rw [he]
  have hsecond : |deriv (deriv (negativeLogTail f)) r| ≤ (A+1)*D*r^(-m) := by
    rw [(negativeLogTail_second_hasDerivAt (by norm_num) hc' hi hj hr).deriv]
    calc
      _ ≤ |-f r|+|massTail f r/r^2| := by
        simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le (-f r) 0 (massTail f r/r^2))
      _ = |f r|+|massTail f r|/r^2 := by rw [abs_neg,abs_div,abs_of_nonneg (sq_nonneg r)]
      _ ≤ D*r^(-m)+A*D*r^(-m) := add_le_add (hb r hr.le) hmass2
      _ = _ := by ring
  interval_cases j
  · simp only [iteratedDeriv_zero,Nat.cast_zero,sub_zero]
    exact hval.trans (by nlinarith [mul_nonneg hD (Real.rpow_nonneg hr0.le (2-m))])
  · simp only [iteratedDeriv_one,Nat.cast_one,show 2-m-1=1-m by ring]
    exact hfirst.trans (by nlinarith [mul_nonneg hD (Real.rpow_nonneg hr0.le (1-m))])
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,Nat.cast_ofNat,show 2-m-2=-m by ring]
      using hsecond

end RadialPower.Transport
