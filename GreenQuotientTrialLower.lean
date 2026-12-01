import GreenQuotientNewtonLower
import GreenQuotientBallSource
import GreenQuotientBallLogLower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual normalized indicator trial source forces the true Dirichlet
solution above the logarithmic barrier on its entire support ball. -/
theorem ball_source_dirichlet_lower {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {c : E} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    (hinside : closedBall c (4*R) ⊆ Ω) {u : E → ℝ}
    (hP : IsH01Poisson Ω (normalizedBallSource c ε) u)
    (hu : ContDiffOn ℝ 1 u Ω) (huc : ContinuousOn u (closure Ω))
    (huz : EqOn u (fun _ => 0) (frontier Ω)) :
    ∀ x ∈ ball c ε, Real.log (R/ε)/(2*Real.pi) ≤ u x := by
  have hsub : ball c ε ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hinside
  have hsep : ∀ x ∈ frontier Ω, ∀ y ∈ Ω,
      normalizedBallSource c ε y ≠ 0 → 2*R ≤ ‖x-y‖ := by
    intro x hx y _hy hfy
    have hxnot : x ∉ Ω := by simpa only [hΩ.interior_eq] using hx.2
    have hxout : x ∉ closedBall c (4*R) := fun hh => hxnot (hinside hh)
    have hxn : 4*R < ‖x-c‖ := by
      simpa only [mem_closedBall,dist_eq_norm,not_le] using hxout
    have hyball : y ∈ ball c ε := by
      by_contra hn
      exact hfy (indicator_of_notMem hn _)
    have hyn : ‖y-c‖ < ε := by simpa only [mem_ball,dist_eq_norm] using hyball
    have ht : ‖x-c‖ ≤ ‖x-y‖+‖y-c‖ := by
      simpa only [dist_eq_norm] using dist_triangle x y c
    linarith
  intro x hx
  obtain ⟨hi,hle⟩ := weak_dirichlet_ge_logarithmic_potential hΩ hb
    (by positivity : 0 < 2*R) (by positivity : 0 ≤ (Real.pi*ε^2)⁻¹)
    (normalizedBallSource_integrable c ε).integrableOn
    (Eventually.of_forall (normalizedBallSource_bound c ε))
    (fun y _ => normalizedBallSource_nonneg c ε y) hsep hP hu huc huz
    x (subset_closure (hsub hx))
  have hball : IntegrableOn (fun y : E =>
      (Real.log ((2*R)/‖x-y‖)/(2*Real.pi))*(Real.pi*ε^2)⁻¹) (ball c ε) := by
    apply (hi.mono_set hsub).congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simp only [normalizedBallSource,indicator_of_mem hy]
  have hfun : (fun y : E => (Real.log ((2*R)/‖x-y‖)/(2*Real.pi))*
      normalizedBallSource c ε y) = (ball c ε).indicator (fun y =>
        (Real.log ((2*R)/‖x-y‖)/(2*Real.pi))*(Real.pi*ε^2)⁻¹) := by
    funext y
    by_cases hy : y ∈ ball c ε
    · simp only [normalizedBallSource,indicator_of_mem hy]
    · simp only [normalizedBallSource,indicator_of_notMem hy,mul_zero]
  rw [hfun,setIntegral_indicator measurableSet_ball,inter_eq_right.mpr hsub] at hle
  exact (ball_logarithmic_potential_lower hR hε c x hx hball).trans hle

/-- The exponential trial radius is chosen from the exponent budget and
the logarithmic height is proved exactly, for the same weak solution. -/
theorem exponential_ball_source_dirichlet_lower {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {c : E} {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hinside : closedBall c (4*R) ⊆ Ω) {u : E → ℝ}
    (hP : IsH01Poisson Ω (normalizedBallSource c (R*Real.exp (-L))) u)
    (hu : ContDiffOn ℝ 1 u Ω) (huc : ContinuousOn u (closure Ω))
    (huz : EqOn u (fun _ => 0) (frontier Ω)) :
    ∀ x ∈ ball c (R*Real.exp (-L)), L/(2*Real.pi) ≤ u x := by
  have hε : 0 < R*Real.exp (-L) := mul_pos hR (Real.exp_pos _)
  have hεR : R*Real.exp (-L) ≤ R := by
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith : -L ≤ 0)) hR.le
    simpa only [mul_one] using hh
  have hlog : Real.log (R/(R*Real.exp (-L))) = L := by
    rw [Real.log_div hR.ne' hε.ne',Real.log_mul hR.ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
  simpa only [hlog] using ball_source_dirichlet_lower hΩ hb hR hε hεR hinside hP hu huc huz

end PlanarPDE.GreenQuotient
