import PaperMulticoreActualComparison
import PaperMulticoreGrowingDomains
import PaperMulticoreRescaledBounds
import LocalDefectActualRescaling
import FinitePowerSource

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE

/-- The normalized equations and the proved physical one-sided bounds
give genuine two-sided estimates on a fixed inner ball. -/
theorem actual_normalized_pair_harnack {D : Domain} {p q δ A B r T C : ℝ}
    (Z : Solution D p q) (hp : 0<p) (hq : 0<q) (hδ : 0<δ) (hA : 0<A) (hB : 0<B)
    {ξ : Plane} (hr : 0<r) (hT : 0<T) (hC : 0≤C)
    (hball : closedBall ξ r⊆D.region) (hsize : 4*T≤r/δ)
    (hbalU : δ^2*q*B^p/A=1) (hbalV : δ^2*p*A^q/B=1)
    (hBval : Z.v ξ=B)
    (hupper : ∀y∈closedBall (0:Plane) (4*T),
      q*(Z.u (ξ+δ • y)/A-1)≤C ∧ p*(Z.v (ξ+δ • y)/B-1)≤0)
    (hcenter : |q*(Z.u ξ/A-1)|≤C) :
    let U := fun y : Plane=>q*(Z.u (ξ+δ • y)/A-1)
    let V := fun y : Plane=>p*(Z.v (ξ+δ • y)/B-1)
    ContDiffOn ℝ 2 U (ball 0 (4*T)) ∧ ContDiffOn ℝ 2 V (ball 0 (4*T)) ∧
      (∀y∈ball (0:Plane) (2*T),
        -Laplacian.laplacian U y=RadialPower.powerSource p (V y) ∧
        -Laplacian.laplacian V y=RadialPower.powerSource q (U y) ∧
        0≤RadialPower.powerSource p (V y) ∧ RadialPower.powerSource p (V y)≤Real.exp C ∧
        0≤RadialPower.powerSource q (U y) ∧ RadialPower.powerSource q (U y)≤Real.exp C) ∧
      ∀y∈closedBall (0:Plane) T,|U y|≤5*C+3*Real.exp C*T^2 ∧
        |V y|≤5*C+3*Real.exp C*T^2 := by
  let U := fun y : Plane=>q*(Z.u (ξ+δ • y)/A-1)
  let V := fun y : Plane=>p*(Z.v (ξ+δ • y)/B-1)
  have hs := RadialPower.LocalDefects.actual_local_normalized_system Z hp hq hr hδ hA hB hball hbalU hbalV
  dsimp only at hs
  have hinc : closedBall (0:Plane) (4*T)⊆(fun y=>ξ+δ • y) ⁻¹' D.region :=
    (closedBall_subset_closedBall hsize).trans hs.2.1
  have hU : ContDiffOn ℝ 2 U (ball 0 (4*T)) := hs.2.2.1.mono (ball_subset_closedBall.trans hinc)
  have hV : ContDiffOn ℝ 2 V (ball 0 (4*T)) := hs.2.2.2.1.mono (ball_subset_closedBall.trans hinc)
  have hsmall : ball (0:Plane) (2*T)⊆closedBall 0 (4*T) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have heq y (hy : y∈ball (0:Plane) (2*T)) :
      -Laplacian.laplacian U y=RadialPower.powerSource p (V y) ∧
      -Laplacian.laplacian V y=RadialPower.powerSource q (U y) ∧
      0≤RadialPower.powerSource p (V y) ∧ RadialPower.powerSource p (V y)≤Real.exp C ∧
      0≤RadialPower.powerSource q (U y) ∧ RadialPower.powerSource q (U y)≤Real.exp C := by
    obtain ⟨hpu,hpv,heu,hev⟩ := hs.2.2.2.2 y (hinc (hsmall hy))
    change 0<1+U y/q at hpu
    change 0<1+V y/p at hpv
    change -Laplacian.laplacian U y=(1+V y/p)^p at heu
    change -Laplacian.laplacian V y=(1+U y/q)^q at hev
    have hubl := (hupper y (hsmall hy)).1
    have hvbl : V y≤C := (hupper y (hsmall hy)).2.trans hC
    exact ⟨by simpa only [RadialPower.powerSource,max_eq_left hpv.le] using heu,
      by simpa only [RadialPower.powerSource,max_eq_left hpu.le] using hev,
      RadialPower.powerSource_nonneg _ _,(RadialPower.powerSource_le_exp hp _).trans (Real.exp_le_exp.mpr hvbl),
      RadialPower.powerSource_nonneg _ _,(RadialPower.powerSource_le_exp hq _).trans (Real.exp_le_exp.mpr hubl)⟩
  have hu0 : |U 0|≤C := by simpa only [U,smul_zero,add_zero] using hcenter
  have hv0 : |V 0|≤C := by simp only [V,smul_zero,add_zero,hBval,div_self hB.ne',sub_self,mul_zero,abs_zero]; exact hC
  have hUbound := poisson_upper_center_gives_absolute_bound hT hC (Real.exp_pos C).le hU
    (fun y hy=>(hupper y (closedBall_subset_closedBall (by linarith : 2*T≤4*T) hy)).1) hu0
    (fun y hy=>by rw [(heq y hy).1]; exact ⟨(heq y hy).2.2.1,(heq y hy).2.2.2.1⟩)
  have hVbound := poisson_upper_center_gives_absolute_bound hT hC (Real.exp_pos C).le hV
    (fun y hy=>((hupper y (closedBall_subset_closedBall (by linarith : 2*T≤4*T) hy)).2).trans hC) hv0
    (fun y hy=>by rw [(heq y hy).2.1]; exact ⟨(heq y hy).2.2.2.2.1,(heq y hy).2.2.2.2.2⟩)
  exact ⟨hU,hV,heq,fun y hy=>⟨hUbound y hy,hVbound y hy⟩⟩

end PlanarArxiv.Multicore
