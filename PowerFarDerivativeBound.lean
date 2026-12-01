import PowerFarCompositeJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem parameterPower_far_raw_jet_bound (N n : ℕ) {p : ℝ×ℝ}
    (hr : 0 < p.1) (hr1 : p.1 ≤ 1)
    (ha : 0 < 1+p.1*p.2) (ha1 : 1+p.1*p.2 ≤ 1) (hn : n≤N)
    {K : ℝ} (hK : 1 ≤ K) (hp : |p.1| ≤ K) (hq : |p.2| ≤ K) :
    ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2) p‖ ≤
      (N.factorial:ℝ)*Real.exp (Real.log (1+p.1*p.2)*p.1⁻¹)*
        ((2:ℝ)^N*((N.factorial:ℝ)^2*((1+p.1*p.2)⁻¹)^(N+1)*(2*K^2)^N)*
          ((N.factorial:ℝ)^2*(p.1⁻¹)^(N+1)))^N := by
  let L := (N.factorial:ℝ)^2*((1+p.1*p.2)⁻¹)^(N+1)*(2*K^2)^N
  let I := (N.factorial:ℝ)^2*(p.1⁻¹)^(N+1)
  let D := (2:ℝ)^N*L*I
  have hfac : (1:ℝ) ≤ (N.factorial:ℝ)^2 := by
    have h : (1:ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
    nlinarith
  have hB : 1 ≤ 2*K^2 := by nlinarith [sq_nonneg (K-1)]
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hfac
      (one_le_pow₀ ((one_le_inv₀ ha).mpr ha1))) (one_le_pow₀ hB)
  have hI : 1 ≤ I := one_le_mul_of_one_le_of_one_le hfac
    (one_le_pow₀ ((one_le_inv₀ hr).mpr hr1))
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hL) hI
  have hlog : ContDiffAt ℝ n (fun q : ℝ×ℝ => Real.log (1+q.1*q.2)) p :=
    ((analyticAt_log ha).contDiffAt (n := (n:ℕ∞ω))).comp p
      (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_snd))
  have hinv : ContDiffAt ℝ n (fun q : ℝ×ℝ => q.1⁻¹) p := contDiffAt_fst.inv hr.ne'
  have hb : ∀ i, 1 ≤ i → i ≤ N →
      ‖iteratedFDeriv ℝ i (fun q : ℝ×ℝ => Real.log (1+q.1*q.2)*q.1⁻¹) p‖ ≤ D := by
    intro i _ hi
    have hlogi : ContDiffAt ℝ i (fun q : ℝ×ℝ => Real.log (1+q.1*q.2)) p :=
      ((analyticAt_log ha).contDiffAt (n := (i:ℕ∞ω))).comp p
        (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_snd))
    exact norm_iteratedFDeriv_product_uniform hlogi (contDiffAt_fst.inv hr.ne') hi
      (le_trans zero_le_one hL) (le_trans zero_le_one hI)
      (fun j hj => log_affine_product_jet_bound N j ha ha1 hj hK hp hq)
      (fun j hj => inverse_first_coordinate_jet_bound N j hr hr1 hj)
  have he := exp_composition_uniform_jet_bound (hlog.mul hinv) hn hD hb
  have hloc : (fun q : ℝ×ℝ => parameterPower q.1 q.2) =ᶠ[𝓝 p]
      (fun q => Real.exp (Real.log (1+q.1*q.2)*q.1⁻¹)) := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hr),
      (continuous_const.add (continuous_fst.mul continuous_snd)).continuousAt.eventually
        (Ioi_mem_nhds ha)] with q hqr hqa
    change 0 < 1+q.1*q.2 at hqa
    simp only [parameterPower,if_pos hqr,max_eq_left hqa.le,Real.rpow_def_of_pos hqa,one_div]
  rw [(hloc.iteratedFDeriv ℝ n).self_of_nhds]
  exact he

end RadialPower

#print axioms RadialPower.parameterPower_far_raw_jet_bound
