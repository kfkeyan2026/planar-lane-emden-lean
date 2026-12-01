import PaperKSGreenBall

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open scoped Topology ENNReal
namespace PlanarArxiv.GreenOperator
local notation "E" => PlanarPDE.Plane

/-- The singular Green lower bound controls the entire source mass in the
ball, without any assumed lower bound on its density or any energy bound. -/
theorem potential_center_ball_mass_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {ξ : E} {δ r : ℝ} (hδ : 0<δ) (hr : 0<r) (hrδ : r≤δ)
    (hin : closedBall ξ (2*δ)⊆D.region)
    {f : E→ℝ} (hf : ContinuousOn f (closure D.region))
    (hf0 : ∀y∈D.region,0 ≤ f y) :
    (Real.log (δ/r)/(2*Real.pi))*(∫y in ball ξ r,f y) ≤ potential D hg f ξ := by
  let : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  let c := Real.log (δ/r)/(2*Real.pi)
  have hξ : ξ∈D.region := hin (mem_closedBall_self (by positivity))
  have hsub : ball ξ r⊆D.region :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hin
  have hf2 := ClassicalH01.continuous_closed_memLp D hf (2:ENNReal)
  have hr2 : MemLp (fun y=>K D hg (ξ,y)) (2:ENNReal) (volume.restrict D.region) := by
    simpa only [ENNReal.ofReal_ofNat] using (uniform_rows D hg 2 (by norm_num)).memLp ξ
  have hi : IntegrableOn (fun y=>K D hg (ξ,y)*f y) D.region := hr2.integrable_mul hf2
  have hfi : IntegrableOn f D.region :=
    (ClassicalH01.continuous_closed_memLp D hf (1:ENNReal)).integrable (by norm_num)
  have hlo : c*(∫y in ball ξ r,f y) ≤ ∫y in ball ξ r,K D hg (ξ,y)*f y := by
    rw [←integral_const_mul]
    apply integral_mono_ae ((hfi.mono_set hsub).const_mul c) (hi.mono_set hsub)
    filter_upwards [ae_restrict_mem measurableSet_ball,(volume.restrict (ball ξ r)).ae_ne ξ]
      with y hy hyξ
    exact mul_le_mul_of_nonneg_right
      (kernel_center_ball_lower D hg hδ hr hrδ hin hy (Ne.symm hyξ)) (hf0 y (hsub hy))
  have hmono : (∫y in ball ξ r,K D hg (ξ,y)*f y) ≤ potential D hg f ξ := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
      exact mul_nonneg (kernel_bounds D hg hξ hy).1 (hf0 y hy)
    · exact Eventually.of_forall hsub
  exact hlo.trans hmono

/-- A bound on the actual first component bounds the logarithmically
weighted source mass around any prescribed interior point. -/
theorem solution_source_ball_mass_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 0<p) (hq : 0<q) (Z : Solution D p q)
    {ξ : E} {δ r : ℝ} (hδ : 0<δ) (hr : 0<r) (hrδ : r≤δ)
    (hin : closedBall ξ (2*δ)⊆D.region) :
    (Real.log (δ/r)/(2*Real.pi))*(∫y in ball ξ r,(Z.v y)^p) ≤ Z.u ξ := by
  have hξ : ξ∈D.region := hin (mem_closedBall_self (by positivity))
  rw [(solution_green_identity D hg hp hq Z).1 (subset_closure hξ)]
  exact potential_center_ball_mass_lower D hg hδ hr hrδ hin
    (Z.continuous_v.rpow_const (fun _ _=>Or.inr hp.le))
    (fun y hy=>Real.rpow_nonneg (Z.positive_v y hy).le _)

theorem solution_source_ball_mass_exp_radius (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 0<p) (hq : 0<q) (Z : Solution D p q)
    {ξ : E} {δ T M : ℝ} (hδ : 0<δ) (hT : 0<T)
    (hin : closedBall ξ (2*δ)⊆D.region) (hM : Z.u ξ≤M) :
    (∫y in ball ξ (δ*Real.exp (-T)),(Z.v y)^p) ≤ (2*Real.pi*M)/T := by
  have hr : 0<δ*Real.exp (-T) := by positivity
  have hle : δ*Real.exp (-T)≤δ := by
    apply mul_le_of_le_one_right hδ.le
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hh := (solution_source_ball_mass_lower D hg hp hq Z hδ hr hle hin).trans hM
  have he : Real.log (δ/(δ*Real.exp (-T)))=T := by
    rw [div_mul_eq_div_div,div_self hδ.ne',one_div,Real.log_inv,Real.log_exp]
    ring
  rw [he] at hh
  apply (le_div_iff₀ hT).mpr
  have h := (div_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mp
    (show T*(∫y in ball ξ (δ*Real.exp (-T)),(Z.v y)^p)/(2*Real.pi)≤M by
      simpa only [div_mul_eq_mul_div] using hh)
  nlinarith

end PlanarArxiv.GreenOperator
