import PaperMorseCutoffDecayIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Basic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
local notation "E" => EuclideanSpace ℝ (Fin 2)

def unitCutoff : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
def exhaustingCutoff (n:ℕ) (x:E) : ℝ := unitCutoff (((n:ℝ)+1)⁻¹ • x)

theorem unitCutoff_inner (x:E) (hx:‖x‖<1) : unitCutoff x=1 :=
  unitCutoff.one_of_mem_closedBall (by simpa only [mem_closedBall,dist_zero_right,unitCutoff] using hx.le)

theorem unitCutoff_outer (x:E) (hx:2≤‖x‖) : unitCutoff x=0 :=
  unitCutoff.zero_of_le_dist (by simpa only [dist_zero_right,unitCutoff] using hx)

theorem exhaustingCutoff_smooth (n:ℕ) : ContDiff ℝ 2 (exhaustingCutoff n) :=
  unitCutoff.contDiff.comp (contDiff_id.const_smul (((n:ℝ)+1)⁻¹))

theorem exhaustingCutoff_compact (n:ℕ) : HasCompactSupport (exhaustingCutoff n) :=
  unitCutoff.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))

theorem exhaustingCutoff_range (n:ℕ) (x:E) :
    0≤exhaustingCutoff n x ∧ exhaustingCutoff n x≤1 :=
  ⟨unitCutoff.nonneg,unitCutoff.le_one⟩

theorem exhaustingCutoff_eventually (x:E) :
    ∀ᶠn:ℕ in atTop,exhaustingCutoff n x=1 := by
  have ht:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop ‖x‖)] with n hn
  apply unitCutoff_inner
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity : 0<(n:ℝ)+1)]
  exact (inv_mul_lt_one₀ (by positivity)).mpr hn

theorem integral_exhaustingCutoff_tendsto {g:E→ℝ} (hg:Integrable g) :
    Tendsto (fun n:ℕ=>∫x,exhaustingCutoff n x*g x) atTop (𝓝 (∫x,g x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x=>‖g x‖)
  · intro n
    exact (exhaustingCutoff_smooth n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact hg.norm
  · intro n
    exact Eventually.of_forall fun x=>by
      rw [norm_mul,Real.norm_of_nonneg (exhaustingCutoff_range n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (exhaustingCutoff_range n x).2
  · exact Eventually.of_forall fun x=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [exhaustingCutoff_eventually x] with n hn
      simp only [hn,one_mul]

end PlanarArxiv.MorseSphere
