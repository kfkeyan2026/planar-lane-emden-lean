import ReversePohozaevLocalSubmean
import SignedGreenTruncatedTrace

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
open SignedGreen DifferentialGeometry.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem continuous_source_local_log_integrable {f:E→ℝ} (hf:Continuous f)
    (R:ℝ) (x:E) : IntegrableOn (fun y=>f y*Real.log ‖x-y‖) (ball 0 R) := by
  let g : E→ℝ := (ball (0:E) R).indicator f
  have hi : IntegrableOn f (ball (0:E) R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) R)).mono_set ball_subset_closedBall
  have hg : Integrable g := hi.integrable_indicator measurableSet_ball
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ᵐy∂volume, |g y| ≤ max M 0 := by
    apply Eventually.of_forall
    intro y
    by_cases hy:y∈ball (0:E) R
    · simpa only [g,indicator_of_mem hy,Real.norm_eq_abs] using
        (hM y (ball_subset_closedBall hy)).trans (le_max_left M 0)
    · simp only [g,indicator_of_notMem hy,abs_zero]; exact le_max_right M 0
  have hs : ∀ᵐ y ∂volume, y ∉ closedBall (0:E) R → g y = 0 := by
    apply Eventually.of_forall
    intro y hy
    exact indicator_of_notMem (fun h=>hy (ball_subset_closedBall h)) _
  have hiN := (newton_minus_common_lifting_eq (isCompact_closedBall (0:E) R)
    (by norm_num : (0:ℝ)<1) hg hs hb x).1
  have he : (fun y=> (-((2*Real.pi)⁻¹))⁻¹ *
      (g y*(-(2*Real.pi)⁻¹*Real.log ‖x-y‖))) =
      (ball (0:E) R).indicator (fun y=>f y*Real.log ‖x-y‖) := by
    funext y
    by_cases hy:y∈ball (0:E) R
    · simp only [g,indicator_of_mem hy]
      field_simp
    · simp only [g,indicator_of_notMem hy,zero_mul,mul_zero]
  have hh := hiN.const_mul (-((2*Real.pi)⁻¹))⁻¹
  rw [he] at hh
  exact (integrable_indicator_iff measurableSet_ball).mp hh

def positiveLocalLogPotential (f:E→ℝ) (R:ℝ) (x:E) : ℝ :=
  (2*Real.pi)⁻¹ * ∫y in ball (0:E) R,
    f y*(Real.log (2*R)-Real.log ‖x-y‖)

theorem positiveLocalLogPotential_eq_newton {f:E→ℝ} (hf:Continuous f)
    (R:ℝ) (x:E) :
    positiveLocalLogPotential f R x =
      newtonPotential ((ball (0:E) R).indicator f) x +
        ((2*Real.pi)⁻¹*Real.log (2*R))*(∫y in ball (0:E) R,f y) := by
  have hi : IntegrableOn f (ball (0:E) R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) R)).mono_set ball_subset_closedBall
  have hl := continuous_source_local_log_integrable hf R x
  have he : (fun y=>(ball (0:E) R).indicator f y *
      (-(2*Real.pi)⁻¹*Real.log ‖x-y‖)) =
      (ball (0:E) R).indicator (fun y=>-(2*Real.pi)⁻¹*(f y*Real.log ‖x-y‖)) := by
    funext y
    by_cases hy:y∈ball (0:E) R
    · simp only [indicator_of_mem hy]; ring
    · simp only [indicator_of_notMem hy,zero_mul]
  unfold positiveLocalLogPotential newtonPotential
  rw [he,integral_indicator measurableSet_ball,integral_const_mul]
  simp_rw [mul_sub]
  rw [integral_sub (hi.mul_const _) hl,integral_mul_const]
  ring

theorem positiveLocalLogPotential_nonneg {f:E→ℝ} (hn:∀y,0≤f y)
    {R:ℝ} (hR:1≤R) {x:E} (hx:x∈closedBall (0:E) R) :
    0≤positiveLocalLogPotential f R x := by
  apply mul_nonneg (by positivity)
  apply setIntegral_nonneg measurableSet_ball
  intro y hy
  apply mul_nonneg (hn y)
  apply sub_nonneg.mpr
  have hx' : ‖x‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hy' : ‖y‖<R := by simpa only [mem_ball,dist_zero_right] using hy
  by_cases hz : x-y=0
  · rw [hz,norm_zero,Real.log_zero]
    exact Real.log_nonneg (by linarith)
  · exact Real.log_le_log (norm_pos_iff.mpr hz) ((norm_sub_le x y).trans (by linarith))

theorem actual_positive_local_newton_decomposition {u f:E→ℝ}
    (hu:ContDiff ℝ 2 u) (hf:Continuous f) (hn:∀y,0≤f y)
    (hP:∀x,-Laplacian.laplacian u x=f x) {R:ℝ} (hR:1≤R) :
    ∃W:E→ℝ,ContDiff ℝ 1 W ∧
      EqOn W (positiveLocalLogPotential f R) (closedBall 0 R) ∧
      (∀x∈closedBall (0:E) R,0≤W x) ∧
      HarmonicOnNhd (fun x=>u x-W x) (ball 0 R) := by
  obtain ⟨N,hN,he,hh⟩ := classical_poisson_local_newton_remainder hu hf hP (by linarith : 0<R)
  let c := ((2*Real.pi)⁻¹*Real.log (2*R))*(∫y in ball (0:E) R,f y)
  let W : E→ℝ := fun x=>N x+c
  have hW : ContDiff ℝ 1 W := hN.add contDiff_const
  have heW : EqOn W (positiveLocalLogPotential f R) (closedBall 0 R) := by
    intro x hx
    rw [positiveLocalLogPotential_eq_newton hf]
    exact congrArg (fun t=>t+c) (he hx)
  refine ⟨W,hW,heW,fun x hx=>?_,?_⟩
  · rw [heW hx]
    exact positiveLocalLogPotential_nonneg hn hR hx
  · intro x hx
    have h := (hh x hx).sub (harmonicAt_const c)
    convert! h using 1
    funext y
    dsimp [W]
    ring

theorem local_harmonic_part_exp_bound {u W:E→ℝ}
    (hu:Continuous u) (hW:Continuous W)
    (hi:Integrable (fun x=>Real.exp (u x)))
    (hn:∀x∈closedBall (0:E) 4,0≤W x)
    (hh:HarmonicOnNhd (fun x=>u x-W x) (ball 0 4))
    {x:E} (hx:‖x‖≤2) :
    Real.pi*Real.exp (u x-W x)≤∫y,Real.exp (u y) := by
  have hs : closedBall x 1⊆ball (0:E) 4 := by
    intro y hy
    have hd : ‖y-x‖≤1 := by simpa only [mem_closedBall,dist_eq_norm] using hy
    have hn' : ‖y‖≤‖y-x‖+‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (y-x) x
    simpa only [mem_ball,dist_zero_right] using (show ‖y‖<4 by linarith)
  have hb := plane_harmonic_exp_disk_submean_local (hu.sub hW) x (hh.mono hs)
  have hic : IntegrableOn (fun y=>Real.exp (u y-W y)) (closedBall x 1) :=
    (Real.continuous_exp.comp (hu.sub hW)).continuousOn.integrableOn_compact (isCompact_closedBall x 1)
  have hmono : (∫y in closedBall x 1,Real.exp (u y-W y))≤
      ∫y in closedBall x 1,Real.exp (u y) := by
    apply setIntegral_mono_on hic hi.integrableOn isClosed_closedBall.measurableSet
    intro y hy
    exact Real.exp_le_exp.mpr (by linarith [hn y (ball_subset_closedBall (hs hy))])
  exact hb.trans (hmono.trans (setIntegral_le_integral hi (Eventually.of_forall fun y=>(Real.exp_pos _).le)))

theorem local_harmonic_center_exp_bound {u W:E→ℝ}
    (hu:Continuous u) (hW:Continuous W)
    (hi:Integrable (fun x=>Real.exp (u x)))
    (hn:∀x∈closedBall (0:E) 2,0≤W x)
    (hh:HarmonicOnNhd (fun x=>u x-W x) (ball 0 2)) :
    Real.pi*Real.exp (u 0-W 0)≤∫y,Real.exp (u y) := by
  have hs : closedBall (0:E) 1⊆ball (0:E) 2 := closedBall_subset_ball (by norm_num)
  have hb := plane_harmonic_exp_disk_submean_local (hu.sub hW) (0:E) (hh.mono hs)
  have hic : IntegrableOn (fun y=>Real.exp (u y-W y)) (closedBall (0:E) 1) :=
    (Real.continuous_exp.comp (hu.sub hW)).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hmono : (∫y in closedBall (0:E) 1,Real.exp (u y-W y))≤
      ∫y in closedBall (0:E) 1,Real.exp (u y) := by
    apply setIntegral_mono_on hic hi.integrableOn isClosed_closedBall.measurableSet
    intro y hy
    exact Real.exp_le_exp.mpr (by linarith [hn y (ball_subset_closedBall (hs hy))])
  exact hb.trans (hmono.trans (setIntegral_le_integral hi (Eventually.of_forall fun y=>(Real.exp_pos _).le)))

end RadialPower.ReversePohozaev
