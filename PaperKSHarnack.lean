import PDELib.Elliptic.DiskDirichlet
import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple
import Mathlib.Analysis.Complex.Harmonic.MeanValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Metric InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace PlanarArxiv.KS

private theorem complex_laplacian_sub {f g : ℂ→ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    Laplacian.laplacian (f-g) z=Laplacian.laplacian f z-Laplacian.laplacian g z :=
  hf.laplacian_sub hg

private theorem unit_herglotz_bound {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖≤1/2) :
    ‖herglotzRieszKernel 0 w z‖≤3 := by
  have hl := norm_sub_norm_le z w
  rw [hz] at hl
  have hd : 0<‖z-w‖ := by linarith
  have hu := norm_add_le z w
  rw [hz] at hu
  simp only [herglotzRieszKernel_def,sub_zero,norm_div]
  exact (div_le_iff₀ hd).mpr (by linarith)

/-- The Poisson kernel gives a genuine Harnack estimate for every
nonnegative harmonic function on the disk. -/
theorem harmonic_unit_harnack {f : ℂ→ℝ}
    (hf : HarmonicContOnCl f (ball 0 1))
    (hn : ∀ z∈sphere (0:ℂ) 1,0≤f z) {w : ℂ} (hw : ‖w‖≤1/2) :
    f w≤3*f 0 := by
  have hwB : w∈ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    linarith
  have hc : ContinuousOn f (sphere (0:ℂ) 1) :=
    hf.continuousOn.mono (by rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)]; exact sphere_subset_closedBall)
  have hk := continuousOn_herglotzRieszKernel_sphere hwB
  have hi : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 w) • f) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    exact (Complex.continuous_re.comp_continuousOn (by simpa using hk)).smul hc
  have hi3 : CircleIntegrable ((3:ℝ) • f) 0 1 :=
    (hc.const_smul 3).circleIntegrable (by norm_num)
  have hm := Real.circleAverage_mono hi hi3 (fun z hz => by
    have hzS : z∈sphere (0:ℂ) 1 := by simpa using hz
    have hzN : ‖z‖=1 := by simpa only [mem_sphere,dist_zero_right] using hzS
    change (herglotzRieszKernel 0 w z).re * f z≤3*f z
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (unit_herglotz_bound hzN hw))) (hn z hzS))
  have hav : Real.circleAverage f 0 1=f 0 :=
    (show HarmonicContOnCl f (ball 0 |(1:ℝ)|) by simpa using hf).circleAverage_eq
  rw [hf.circleAverage_re_herglotzRieszKernel_smul hwB,
    Real.circleAverage_smul,hav] at hm
  exact hm

/-- A nonnegative subharmonic defect which vanishes at the center has
quadratic control by its actual Laplacian bound; no Harnack premise is assumed. -/
theorem unit_disk_defect_bound {w : ℂ→ℝ} {F : ℝ}
    (hc : ContinuousOn w (closedBall 0 1))
    (hd : ∀ z∈ball (0:ℂ) 1,ContDiffAt ℝ 2 w z)
    (hn : ∀ z∈closedBall (0:ℂ) 1,0≤w z)
    (hzero : w 0=0)
    (hΔ : ∀ z∈ball (0:ℂ) 1,0≤Laplacian.laplacian w z ∧
      Laplacian.laplacian w z≤F) :
    ∀ z∈closedBall (0:ℂ) (1/2),w z≤3*F/4 := by
  let H := PDELib.Elliptic.DiskDirichlet.solution w
  have hH : HarmonicContOnCl H (ball 0 1) :=
    PDELib.Elliptic.DiskDirichlet.classical_solution (hc.mono sphere_subset_closedBall)
  have ht : EqOn H w (sphere 0 1) := PDELib.Elliptic.DiskDirichlet.solution_boundary w
  have hHC : ContinuousOn H (closedBall 0 1) := by
    simpa only [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)] using hH.continuousOn
  have hHD (z:ℂ) (hz:z∈ball (0:ℂ) 1) : ContDiffAt ℝ 2 H z :=
    (hH.harmonicOnNhd z hz).1
  have hHL (z:ℂ) (hz:z∈ball (0:ℂ) 1) : Laplacian.laplacian H z=0 :=
    (hH.harmonicOnNhd z hz).2.eq_of_nhds
  have hbelow : ∀ z∈closedBall (0:ℂ) 1,w z≤H z := by
    have hh : ∀ z∈closure (ball (0:ℂ) 1),(w-H) z≤(0:ℝ) := by
      apply DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
        (isCompact_closedBall (0:ℂ) 1 |>.of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
      · simpa only [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)] using (hc.sub hHC).upperSemicontinuousOn
      · intro z hz
        rw [isOpen_ball.interior_eq] at hz
        exact (hd z hz).sub (hHD z hz)
      · intro z hz
        rw [isOpen_ball.interior_eq] at hz
        rw [(hd z hz).laplacian_sub (hHD z hz),hHL z hz,sub_zero]
        exact (hΔ z hz).1
      · intro z hz
        rw [frontier_ball _ (by norm_num)] at hz
        change w z-H z≤0
        rw [ht hz,sub_self]
    intro z hz
    have hh' := hh z (by simpa only [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)] using hz)
    exact sub_nonpos.mp hh'
  let B : ℂ→ℝ := fun z=>F/4*(1-‖z‖^2)
  have hBD : ContDiff ℝ 2 B := contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  have hBL (z:ℂ) : Laplacian.laplacian B z = -F := by
    let v : ℂ→ℝ := (fun _=>1)-(fun z=>‖z‖^2)
    have hv : ContDiffAt ℝ 2 v z := contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
    have he : Laplacian.laplacian v z = -4 := by
      rw [complex_laplacian_sub (f:=fun _:ℂ=>(1:ℝ)) contDiffAt_const
        (contDiff_norm_sq ℝ).contDiffAt]
      norm_num [laplacian_const,InnerProductSpace.laplacian_norm_sq,Complex.finrank_real_complex]
    have hb : Laplacian.laplacian B z=(F/4)*Laplacian.laplacian v z :=
      laplacian_smul (F/4) hv
    rw [hb,he]
    ring
  have hupper : ∀ z∈closedBall (0:ℂ) 1,H z-w z≤B z := by
    have hh : ∀ z∈closure (ball (0:ℂ) 1),(H-w-B) z≤(0:ℝ) := by
      apply DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
        (isCompact_closedBall (0:ℂ) 1 |>.of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
      · simpa only [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)] using
          ((hHC.sub hc).sub hBD.continuous.continuousOn).upperSemicontinuousOn
      · intro z hz
        rw [isOpen_ball.interior_eq] at hz
        exact ((hHD z hz).sub (hd z hz)).sub hBD.contDiffAt
      · intro z hz
        rw [isOpen_ball.interior_eq] at hz
        rw [complex_laplacian_sub (f:=H-w) ((hHD z hz).sub (hd z hz)) hBD.contDiffAt,
          complex_laplacian_sub (hHD z hz) (hd z hz),hHL z hz,hBL]
        linarith [(hΔ z hz).2]
      · intro z hz
        rw [frontier_ball _ (by norm_num)] at hz
        have hzN : ‖z‖=1 := by simpa only [mem_sphere,dist_zero_right] using hz
        simp only [Pi.sub_apply,ht hz,B,hzN,one_pow,sub_self,mul_zero,le_refl]
    intro z hz
    have hh' := hh z (by simpa only [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)] using hz)
    exact sub_nonpos.mp hh'
  have hcenter : H 0≤F/4 := by
    have h := hupper 0 (mem_closedBall_self (by norm_num))
    simpa [hzero,B] using h
  intro z hz
  have hzN : ‖z‖≤1/2 := by simpa only [mem_closedBall,dist_zero_right] using hz
  have hhar := harmonic_unit_harnack hH (fun y hy=>by
    rw [ht hy]; exact hn y (sphere_subset_closedBall hy)) hzN
  have hz1 : z∈closedBall (0:ℂ) 1 :=
    closedBall_subset_closedBall (by norm_num) hz
  linarith [hbelow z hz1]

end PlanarArxiv.KS
