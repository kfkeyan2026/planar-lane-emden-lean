import PaperMulticoreCanonicalContinuity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE RadialShooting
local notation "Plane" => PlanarPDE.Plane

def canonicalU (κ : ℝ) (x : Plane) : ℝ :=
  (globalSolution (massRatioParameter globalSolution κ)).u ‖x‖
def canonicalV (κ : ℝ) (x : Plane) : ℝ :=
  (globalSolution (massRatioParameter globalSolution κ)).v ‖x‖

def pairJetDistance (u v U V : Plane→ℝ) (x : Plane) : ℝ :=
  |u x-U x|+|v x-V x|+
  ‖fderiv ℝ u x-fderiv ℝ U x‖+‖fderiv ℝ v x-fderiv ℝ V x‖+
  ‖iteratedFDeriv ℝ 2 u x-iteratedFDeriv ℝ 2 U x‖+
  ‖iteratedFDeriv ℝ 2 v x-iteratedFDeriv ℝ 2 V x‖

/-- The canonical family is continuous in the uniform true planar C²
jets on each fixed ball, also at the central point. -/
theorem canonical_C2_uniform_convergence {κ : ℕ→ℝ} {κ₀ : ℝ}
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hk₀ : 0<κ₀) {R : ℝ} (hR : 0≤R) :
    ∀ε>0,∀ᶠn in atTop,∀x∈closedBall (0:Plane) R,
      pairJetDistance (canonicalU (κ n)) (canonicalV (κ n))
        (canonicalU κ₀) (canonicalV κ₀) x<ε := by
  let σ := fun n=>massRatioParameter globalSolution (κ n)
  let σ₀ := massRatioParameter globalSolution κ₀
  have hσ : Tendsto σ atTop (𝓝 σ₀) :=
    (massRatioParameter_continuousAt globalSolution hk₀).tendsto.comp hκ
  obtain ⟨C,hC,hbound⟩ := entire_shooting_C2_parameter_bound (σ₀+1) R hR
  have hh : Tendsto (fun n=>C*|σ n-σ₀|) atTop (𝓝 0) := by
    simpa using ((hσ.sub_const σ₀).abs.const_mul C)
  intro ε hε
  filter_upwards [hσ.eventually (gt_mem_nhds (show σ₀<σ₀+1 by linarith)),
    hh.eventually (gt_mem_nhds hε)] with n hn he x hx
  have hb := hbound (σ n) σ₀ hn.le (by linarith) (globalSolution (σ n))
    (globalSolution σ₀) x (by simpa only [mem_closedBall,dist_zero_right] using hx)
  exact hb.trans_lt he

theorem pairJetDistance_triangle (u v U V a b : Plane→ℝ) (x : Plane) :
    pairJetDistance u v a b x≤pairJetDistance u v U V x+pairJetDistance U V a b x := by
  dsimp [pairJetDistance]
  linarith [abs_sub_le (u x) (U x) (a x),abs_sub_le (v x) (V x) (b x),
    norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ u x) (fderiv ℝ U x) (fderiv ℝ a x),
    norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ v x) (fderiv ℝ V x) (fderiv ℝ b x),
    norm_sub_le_norm_sub_add_norm_sub (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 U x) (iteratedFDeriv ℝ 2 a x),
    norm_sub_le_norm_sub_add_norm_sub (iteratedFDeriv ℝ 2 v x) (iteratedFDeriv ℝ 2 V x) (iteratedFDeriv ℝ 2 b x)]

theorem pairJetDistance_comm (u v U V : Plane→ℝ) (x : Plane) :
    pairJetDistance u v U V x=pairJetDistance U V u v x := by
  simp only [pairJetDistance,abs_sub_comm,norm_sub_rev]

end PlanarArxiv.Multicore
