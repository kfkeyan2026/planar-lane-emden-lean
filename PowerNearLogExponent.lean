import PowerNearProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

def powerLogExponent (p : ℝ×ℝ) : ℝ := p.2 * logQuotient (p.1*p.2)

theorem powerLogExponent_analytic {p : ℝ×ℝ} (hp : -1 < p.1*p.2) :
    AnalyticAt ℝ powerLogExponent p := by
  have hl : AnalyticAt ℝ (fun q : ℝ×ℝ => logQuotient (q.1*q.2)) p := by
    apply AnalyticAt.comp _ (analyticAt_fst.mul analyticAt_snd)
    exact logQuotient_analytic hp
  exact analyticAt_snd.mul hl

theorem near_composed_log_bound {N n : ℕ} (hn : n ≤ N) {C K : ℝ} (hC : 1 ≤ C)
    (hc : ∀ i ≤ N, ∀ t ∈ Icc (-1/2:ℝ) (1/2), ‖iteratedFDeriv ℝ i logQuotient t‖ ≤ C)
    (p : ℝ×ℝ) (hK : 1 ≤ K) (hp : |p.1| ≤ K) (hq : |p.2| ≤ K)
    (ht : p.1*p.2 ∈ Icc (-1/2:ℝ) (1/2)) :
    ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => logQuotient (q.1*q.2)) p‖ ≤
      N.factorial * C * (2*K^2)^N := by
  have hb := norm_iteratedFDeriv_comp_at_le (n := n)
    (contDiffAt_fst.mul contDiffAt_snd)
    ((logQuotient_analytic (by linarith [ht.1])).contDiffAt)
    (fun i hi => hc i (hi.trans hn) (p.1*p.2) ht)
    (fun i hi _ => iterated_product_coordinates_geometric_bound i hi p hK hp hq)
  refine hb.trans ?_
  have hfact : (n.factorial:ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hn
  have hbase : 1 ≤ 2*K^2 := by nlinarith
  gcongr

theorem near_log_exponent_jet_bound {N n : ℕ} (hn : n ≤ N) {C K : ℝ} (hC : 1 ≤ C)
    (hc : ∀ i ≤ N, ∀ t ∈ Icc (-1/2:ℝ) (1/2), ‖iteratedFDeriv ℝ i logQuotient t‖ ≤ C)
    (p : ℝ×ℝ) (hK : 1 ≤ K) (hp : |p.1| ≤ K) (hq : |p.2| ≤ K)
    (ht : p.1*p.2 ∈ Icc (-1/2:ℝ) (1/2)) :
    ‖iteratedFDeriv ℝ n powerLogExponent p‖ ≤
      (2^N * N.factorial * C * 2^N) * K^(2*N+1) := by
  have hk0 : 0 ≤ K := by linarith
  have hlog : ContDiffAt ℝ n (fun q : ℝ×ℝ => logQuotient (q.1*q.2)) p := by
    apply AnalyticAt.contDiffAt
    apply AnalyticAt.comp _ (analyticAt_fst.mul analyticAt_snd)
    exact logQuotient_analytic (by change -1 < p.1*p.2; linarith [ht.1])
  have hsnd : ∀ i, ‖iteratedFDeriv ℝ i (fun q : ℝ×ℝ => q.2) p‖ ≤ K := by
    intro i
    exact norm_iteratedFDeriv_linear_le (ContinuousLinearMap.snd ℝ ℝ ℝ) p i hk0 hq
      ((ContinuousLinearMap.norm_snd_le ..).trans hK)
  have hb := norm_iteratedFDeriv_mul_at_le contDiffAt_snd hlog
  change ‖iteratedFDeriv ℝ n powerLogExponent p‖ ≤ _ at hb
  refine hb.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * K *
        (N.factorial * C * (2*K^2)^N) := by
      gcongr with i hi
      · exact hsnd i
      · exact near_composed_log_bound (Nat.sub_le n i |>.trans hn) hC hc p hK hp hq ht
    _ = 2^n * K * (N.factorial * C * (2*K^2)^N) := by
      simp only [← Finset.sum_mul]
      rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2^N * K * (N.factorial * C * (2*K^2)^N) := by
      gcongr
      norm_num
    _ = (2^N * N.factorial * C * 2^N) * K^(2*N+1) := by
      rw [mul_pow, ← pow_mul, pow_add, pow_one]
      ring

end RadialPower

#print axioms RadialPower.powerLogExponent_analytic
#print axioms RadialPower.near_composed_log_bound
#print axioms RadialPower.near_log_exponent_jet_bound
