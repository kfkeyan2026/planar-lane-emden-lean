import ConstructionPowerSourceLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option warningAsError true

noncomputable section

namespace RadialPower.LocalDefects

open Set Filter Metric InnerProductSpace
open scoped Topology

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem laplacian_tendsto_of_second_jets
    {u : ℕ → E → ℝ} {U : E → ℝ} (x : E)
    (h : Tendsto (fun n => iteratedFDeriv ℝ 2 (u n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x))) :
    Tendsto (fun n => Laplacian.laplacian (u n) x) atTop
      (𝓝 (Laplacian.laplacian U x)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have htrace :
      Continuous
        (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ =>
          ∑ i : Fin 2, T ![b i, b i]) := by
    fun_prop
  have ht := htrace.continuousAt.tendsto.comp h
  simpa only [Function.comp_def,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      _ (EuclideanSpace.basisFun (Fin 2) ℝ), b] using ht

theorem entire_system_of_local_jets
    {p q R : ℕ → ℝ} {u v : ℕ → E → ℝ} {U V : E → ℝ}
    (hp : Tendsto p atTop atTop)
    (hq : Tendsto q atTop atTop)
    (hR : Tendsto R atTop atTop)
    (he : ∀ n x, x ∈ ball (0 : E) (R n) →
      0 ≤ 1 + u n x / q n ∧
      0 ≤ 1 + v n x / p n ∧
      -Laplacian.laplacian (u n) x = (1 + v n x / p n) ^ (p n) ∧
      -Laplacian.laplacian (v n) x = (1 + u n x / q n) ^ (q n))
    (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (U x)))
    (hv : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (V x)))
    (hu2 : ∀ x, Tendsto (fun n => iteratedFDeriv ℝ 2 (u n) x)
      atTop (𝓝 (iteratedFDeriv ℝ 2 U x)))
    (hv2 : ∀ x, Tendsto (fun n => iteratedFDeriv ℝ 2 (v n) x)
      atTop (𝓝 (iteratedFDeriv ℝ 2 V x))) :
    ∀ x, -Laplacian.laplacian U x = Real.exp (V x) ∧
      -Laplacian.laplacian V x = Real.exp (U x) := by
  intro x
  have hball : ∀ᶠ n in atTop, x ∈ ball (0 : E) (R n) := by
    filter_upwards [hR.eventually (eventually_gt_atTop ‖x‖)] with n hn
    simpa only [mem_ball, dist_zero_right] using hn
  have hevent : ∀ᶠ n in atTop,
      0 ≤ 1 + u n x / q n ∧
      0 ≤ 1 + v n x / p n ∧
      -Laplacian.laplacian (u n) x = (1 + v n x / p n) ^ (p n) ∧
      -Laplacian.laplacian (v n) x = (1 + u n x / q n) ^ (q n) := by
    filter_upwards [hball] with n hn
    exact he n x hn
  have hp_pos : ∀ᶠ n in atTop, 0 < p n :=
    hp.eventually (eventually_gt_atTop (0 : ℝ))
  have hq_pos : ∀ᶠ n in atTop, 0 < q n :=
    hq.eventually (eventually_gt_atTop (0 : ℝ))
  have hsource_u :
      Tendsto (fun n => -Laplacian.laplacian (u n) x) atTop
        (𝓝 (Real.exp (V x))) := by
    apply (RadialPower.powerSource_tendsto_exp_of_exponent hp (hv x)).congr'
    filter_upwards [hevent, hp_pos] with n hn hpn
    have hb := hn.2.1
    simpa [RadialPower.powerSource, hpn, hpn.ne',
      hb, max_eq_left hb, max_eq_right hb, abs_of_nonneg hb,
      not_lt.mpr hb] using hn.2.2.1.symm
  have hsource_v :
      Tendsto (fun n => -Laplacian.laplacian (v n) x) atTop
        (𝓝 (Real.exp (U x))) := by
    apply (RadialPower.powerSource_tendsto_exp_of_exponent hq (hu x)).congr'
    filter_upwards [hevent, hq_pos] with n hn hqn
    have hb := hn.1
    simpa [RadialPower.powerSource, hqn, hqn.ne',
      hb, max_eq_left hb, max_eq_right hb, abs_of_nonneg hb,
      not_lt.mpr hb] using hn.2.2.2.symm
  exact ⟨
    tendsto_nhds_unique
      (laplacian_tendsto_of_second_jets x (hu2 x)).neg hsource_u,
    tendsto_nhds_unique
      (laplacian_tendsto_of_second_jets x (hv2 x)).neg hsource_v⟩

end RadialPower.LocalDefects
