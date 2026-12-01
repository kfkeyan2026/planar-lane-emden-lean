import PaperInteriorHessianConvergence
import PaperMulticoreSourceFirstJets
import FiniteExpansionArgumentRegularity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE RadialPower PlanarArxiv.Concentration

theorem uniform_norm_difference_of_convergence {X F : Type*} [NormedAddCommGroup F]
    {u : ℕ → X → F} {U : X → F} {S : Set X}
    (h : TendstoUniformlyOn u U atTop S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, ‖u n x-U x‖ < ε := by
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn x hx
  simpa only [dist_eq_norm,norm_sub_rev] using hn x hx

/-- The iterated second jet is the actual bilinear Hessian, with the same
operator control. No differentiability hypothesis is needed for this identity. -/
theorem second_jet_difference_le_hessian (u U : Plane → ℝ) (x : Plane) :
    ‖iteratedFDeriv ℝ 2 u x-iteratedFDeriv ℝ 2 U x‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ U) x‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound
    (f:=iteratedFDeriv ℝ 2 u x-iteratedFDeriv ℝ 2 U x)
    (norm_nonneg (fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ U) x))
  intro m
  simp only [sub_apply,iteratedFDeriv_two_apply,Fin.prod_univ_two]
  let H := fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ U) x
  change ‖H (m 0) (m 1)‖ ≤ ‖H‖*(‖m 0‖*‖m 1‖)
  calc
    ‖H (m 0) (m 1)‖ ≤ ‖H (m 0)‖*‖m 1‖ := (H (m 0)).le_opNorm _
    _ ≤ (‖H‖*‖m 0‖)*‖m 1‖ := mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
    _ = ‖H‖*(‖m 0‖*‖m 1‖) := mul_assoc _ _ _

/-- For the actual semilinear system, the local C¹ convergence already
forces local uniform convergence of both genuine second jets. -/
theorem semilinear_second_jets_locally_uniform
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (u v : ℕ → Plane → ℝ) {U V : Plane → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hpu : ∀ x, -Laplacian.laplacian U x = Real.exp (V x))
    (hpv : ∀ x, -Laplacian.laplacian V x = Real.exp (U x))
    (hu : ∀ R : ℝ, TendstoUniformlyOn u U atTop (closedBall 0 R))
    (hv : ∀ R : ℝ, TendstoUniformlyOn v V atTop (closedBall 0 R))
    (hdu : ∀ R : ℝ, TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ U) atTop (closedBall 0 R))
    (hdv : ∀ R : ℝ, TendstoUniformlyOn (fun n => fderiv ℝ (v n)) (fderiv ℝ V) atTop (closedBall 0 R))
    (hreg : ∀ R > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ 2 (u n) (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 (v n) (ball 0 (2*R)) ∧
      ∀ y ∈ ball (0:Plane) R, -Laplacian.laplacian (u n) y = powerSource (p n) (v n y) ∧
        -Laplacian.laplacian (v n) y = powerSource (q n) (u n y)) :
    ∀ R > 0,
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ 2 (u n)) (iteratedFDeriv ℝ 2 U) atTop (closedBall 0 R) ∧
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ 2 (v n)) (iteratedFDeriv ℝ 2 V) atTop (closedBall 0 R) := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have hsu := power_source_first_jets_locally_uniform hpt hV1 hv hdv
    (fun R hR => (hreg R hR).mono fun _ hn => hn.2.1.of_le (by norm_num))
  have hsv := power_source_first_jets_locally_uniform hqt hU1 hu hdu
    (fun R hR => (hreg R hR).mono fun _ hn => hn.1.of_le (by norm_num))
  have hHu := poisson_hessians_converge_of_first_jets u (fun n y => powerSource (p n) (v n y))
    hU (Real.contDiff_exp.comp hV1) hpu (fun R _ => hdu R) hsu (by
      intro R hR
      filter_upwards [hreg R hR,hpt.eventually_gt_atTop 1] with n hn hp
      have hsub : ball (0:Plane) R ⊆ ball 0 (2*R) := ball_subset_ball (by linarith)
      exact ⟨hn.1.mono hsub,
        (powerSource_argument_contDiff 1 (zero_lt_one.trans hp) (by simpa using hp)).comp_contDiffOn
          ((hn.2.1.mono hsub).of_le (by norm_num)),fun y hy => (hn.2.2 y hy).1⟩)
  have hHv := poisson_hessians_converge_of_first_jets v (fun n y => powerSource (q n) (u n y))
    hV (Real.contDiff_exp.comp hU1) hpv (fun R _ => hdv R) hsv (by
      intro R hR
      filter_upwards [hreg R hR,hqt.eventually_gt_atTop 1] with n hn hq
      have hsub : ball (0:Plane) R ⊆ ball 0 (2*R) := ball_subset_ball (by linarith)
      exact ⟨hn.2.1.mono hsub,
        (powerSource_argument_contDiff 1 (zero_lt_one.trans hq) (by simpa using hq)).comp_contDiffOn
          ((hn.1.mono hsub).of_le (by norm_num)),fun y hy => (hn.2.2 y hy).2⟩)
  have hconvert (w : ℕ → Plane → ℝ) (W : Plane → ℝ) (R : ℝ)
      (hh : TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (w n)))
        (fderiv ℝ (fderiv ℝ W)) atTop (closedBall 0 R)) :
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ 2 (w n)) (iteratedFDeriv ℝ 2 W) atTop (closedBall 0 R) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hnorm := uniform_norm_difference_of_convergence
      (F:=Plane →L[ℝ] Plane →L[ℝ] ℝ) hh
    filter_upwards [hnorm ε hε] with n hn x hx
    have hb := second_jet_difference_le_hessian (w n) W x
    have he : ‖fderiv ℝ (fderiv ℝ (w n)) x-fderiv ℝ (fderiv ℝ W) x‖ < ε := by
      exact hn x hx
    simpa only [dist_eq_norm,norm_sub_rev] using hb.trans_lt he
  exact fun R hR => ⟨hconvert u U R (hHu R hR),hconvert v V R (hHv R hR)⟩

end PlanarArxiv.Multicore
