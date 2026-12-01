import PaperIdentificationCoreTestEstimate
import PaperPerronDiagonal
import GeometricCompactSlice

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.Geometric
local notation "Plane" => PlanarPDE.Plane

theorem compact_kernel_moving_core_tests {F:Plane×Plane→ℝ} {a:Plane} {r:ℝ}
    (hr:0<r) {T:Set Plane} (hT:IsCompact T)
    (hF:∀y∈closedBall a (3*r),∀x∈T,ContDiffAt ℝ 1 F (y,x)) :
    ∃C>0,∀x∈T,∀ξ∈closedBall a r,∀R:ℝ,0<R→R≤r→
      ContinuousOn (fun y=>F (y,x)) (closedBall ξ R) ∧
      (∀y∈closedBall ξ R,|F (y,x)|≤C) ∧
      (∀y∈closedBall ξ R,|F (y,x)-F (ξ,x)|≤C*‖y-ξ‖) := by
  obtain ⟨C,hC,hbound⟩:=compact_joint_C1_spatial_bound (F:=F)
    ((isCompact_closedBall a (3*r)).prod hT) (fun z hz=>hF z.1 hz.1 z.2 hz.2)
  refine ⟨C,hC,?_⟩
  intro x hx ξ hξ R hR hRr
  have hsub:closedBall ξ R⊆closedBall a (3*r):=by
    intro y hy
    have ht:=dist_triangle y ξ a
    have h1:=mem_closedBall.mp hy
    have h2:=mem_closedBall.mp hξ
    exact mem_closedBall.mpr (by linarith)
  have hb (y:Plane) (hy:y∈closedBall ξ R):=
    hbound (y,x) ⟨hsub hy,hx⟩
  refine ⟨fun y hy=>(hb y hy).1.continuousAt.continuousWithinAt,
    fun y hy=>(hb y hy).2.1,?_⟩
  intro y hy
  have hl:=(convex_closedBall ξ R).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=fun z=>F (z,x))
    (fun z hz=>(hb z hz).1.differentiableAt (by norm_num))
    (fun z hz=>(hb z hz).2.2) (mem_closedBall_self hR.le) hy
  simpa only [Real.norm_eq_abs] using hl

/-- Genuine Perron regular kernels, tested in the source variable on
moving cores. The observation set is fixed before the center and source. -/
theorem regularValue_moving_core_tests (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a:Plane} {r:ℝ} (hr:0<r) (hball:closedBall a (3*r)⊆D.region)
    {T:Set Plane} (hT:IsCompact T) (hTD:T⊆D.region) :
    ∃C>0,∀x∈T,∀ξ∈closedBall a r,∀R:ℝ,0<R→R≤r→
      ContinuousOn (fun y=>Perron.regularValue D hg x y) (closedBall ξ R) ∧
      (∀y∈closedBall ξ R,|Perron.regularValue D hg x y|≤C) ∧
      (∀y∈closedBall ξ R,|Perron.regularValue D hg x y-Perron.regularValue D hg x ξ|≤C*‖y-ξ‖) := by
  apply compact_kernel_moving_core_tests (F:=fun z=>Perron.regularValue D hg z.2 z.1) (a:=a) hr hT
  intro y hy x hx
  have hh:ContDiffAt ℝ 1 (fun z:Plane×Plane=>Perron.regularValue D hg z.1 z.2) (x,y):=
    ((Perron.regularValue_joint_C2 D hg).of_le (by norm_num : (1:ℕ∞ω)≤2)).contDiffAt
      ((D.isOpen.prod D.isOpen).mem_nhds ⟨hTD hx,hball hy⟩)
  exact hh.comp (y,x) (contDiffAt_snd.prodMk contDiffAt_fst)

/-- Genuine off-diagonal Perron Green kernels have the same uniform
source tests on each core separated from the compact observation set. -/
theorem green_moving_core_tests (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a:Plane} {r:ℝ} (hr:0<r) (hball:closedBall a (3*r)⊆D.region)
    {T:Set Plane} (hT:IsCompact T) (hTD:T⊆D.region)
    (hsep:∀x∈T,∀y∈closedBall a (3*r),x≠y) :
    ∃C>0,∀x∈T,∀ξ∈closedBall a r,∀R:ℝ,0<R→R≤r→
      ContinuousOn (fun y=>Perron.green D hg x y) (closedBall ξ R) ∧
      (∀y∈closedBall ξ R,|Perron.green D hg x y|≤C) ∧
      (∀y∈closedBall ξ R,|Perron.green D hg x y-Perron.green D hg x ξ|≤C*‖y-ξ‖) := by
  apply compact_kernel_moving_core_tests (F:=fun z=>Perron.green D hg z.2 z.1) (a:=a) hr hT
  intro y hy x hx
  exact (Perron.green_C1 D hg (hTD hx) (hball hy) (hsep x hx y hy)).comp
    (y,x) (contDiffAt_snd.prodMk contDiffAt_fst)

end PlanarArxiv.Multicore
