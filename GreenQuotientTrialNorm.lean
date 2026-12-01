import GreenQuotientTrialLower
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace PlanarPDE.GreenQuotient
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exact real norm of a constant indicator, in the original domain measure. -/
theorem ball_indicator_realLpNorm {Ω : Set E} {c : E} {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hsub : ball c ε ⊆ Ω) (a : ℝ) :
    (eLpNorm ((ball c ε).indicator (fun _ => a)) (ENNReal.ofReal r)
      (volume.restrict Ω)).toReal = |a| * (Real.pi*ε^2) ^ (1/r) := by
  rw [eLpNorm_indicator_const measurableSet_ball
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,toReal_enorm,
    ENNReal.toReal_ofReal hr.le,Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr hsub]
  rw [← measureReal_def,plane_ball_real_volume c hε.le,Real.norm_eq_abs]

/-- The normalized ball source has its exact Lr norm, not just an upper estimate. -/
theorem normalizedBallSource_realLpNorm {Ω : Set E} {c : E} {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hsub : ball c ε ⊆ Ω) :
    (eLpNorm (normalizedBallSource c ε) (ENNReal.ofReal r)
      (volume.restrict Ω)).toReal = (Real.pi*ε^2) ^ (1/r-1) := by
  have hV : 0 < Real.pi*ε^2 := by positivity
  rw [normalizedBallSource,ball_indicator_realLpNorm hε hr hsub,
    abs_of_pos (inv_pos.mpr hV),Real.rpow_sub hV,Real.rpow_one]
  ring

/-- A genuine lower bound on the solution's support gives a genuine Ls lower bound. -/
theorem ball_lower_realLpNorm {Ω : Set E} {c : E} {ε s a : ℝ} {u : E → ℝ}
    (hε : 0 < ε) (hs : 0 < s) (ha : 0 ≤ a) (hsub : ball c ε ⊆ Ω)
    (hu : MemLp u (ENNReal.ofReal s) (volume.restrict Ω))
    (hlower : ∀x∈ball c ε, a ≤ u x) :
    a*(Real.pi*ε^2)^(1/s) ≤
      (eLpNorm u (ENNReal.ofReal s) (volume.restrict Ω)).toReal := by
  have hmono : eLpNorm ((ball c ε).indicator (fun _ => a)) (ENNReal.ofReal s)
      (volume.restrict Ω) ≤ eLpNorm u (ENNReal.ofReal s) (volume.restrict Ω) := by
    apply eLpNorm_mono_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x∈ball c ε
    · simp only [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg ha]
      exact (hlower x hx).trans (le_abs_self _)
    · simp only [indicator_of_notMem hx,norm_zero]
      exact norm_nonneg _
  have hh := ENNReal.toReal_mono hu.eLpNorm_ne_top hmono
  simpa only [ball_indicator_realLpNorm hε hs hsub,abs_of_nonneg ha] using hh

/-- The exact ball trial norm quotient, before optimizing the logarithmic height. -/
theorem ball_trial_norm_quotient {Ω : Set E} {c : E} {ε r s L : ℝ} {u : E → ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    (hsub : ball c ε ⊆ Ω)
    (hu : MemLp u (ENNReal.ofReal s) (volume.restrict Ω))
    (hlower : ∀x∈ball c ε, L/(2*Real.pi) ≤ u x) :
    (eLpNorm (normalizedBallSource c ε) (ENNReal.ofReal r)
      (volume.restrict Ω)).toReal /
      (eLpNorm u (ENNReal.ofReal s) (volume.restrict Ω)).toReal ≤
      (2*Real.pi/L)*(Real.pi*ε^2)^(-(1-1/r+1/s)) := by
  have hV : 0 < Real.pi*ε^2 := by positivity
  have hden := ball_lower_realLpNorm hε hs (by positivity : 0 ≤ L/(2*Real.pi))
    hsub hu hlower
  rw [normalizedBallSource_realLpNorm hε hr hsub]
  calc
    _ ≤ (Real.pi*ε^2)^(1/r-1) / ((L/(2*Real.pi))*(Real.pi*ε^2)^(1/s)) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hV.le _) (by positivity) hden
    _ = (2*Real.pi/L)*((Real.pi*ε^2)^(1/r-1)/(Real.pi*ε^2)^(1/s)) := by
      field_simp
    _ = _ := by
      rw [← Real.rpow_sub hV]
      congr 2
      ring


/-- Exact optimization of the trial radius at L=1/(2 sigma). -/
theorem optimized_ball_trial_factor {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    (2*Real.pi/(1/(2*σ))) *
      (Real.pi*(R*Real.exp (-(1/(2*σ))))^2)^(-σ) =
      4*Real.pi*Real.exp 1*σ*(Real.pi*R^2)^(-σ) := by
  have hv : 0 < Real.pi*R^2 := by positivity
  have he : Real.pi*(R*Real.exp (-(1/(2*σ))))^2 =
      (Real.pi*R^2)*Real.exp (-(1/σ)) := by
    rw [mul_pow]
    have hexp : (Real.exp (-(1/(2*σ))))^2 = Real.exp (-(1/σ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
      ring
    rw [hexp]
    ring
  rw [he,Real.mul_rpow hv.le (Real.exp_pos _).le,← Real.exp_mul]
  have hex : -(1/σ)*(-σ) = 1 := by field_simp
  rw [hex]
  field_simp
  ring

/-- A true weak solution for the normalized exponential-ball source attains
 the optimized upper bound on the actual Lr-to-Ls norm quotient. -/
theorem actual_exponential_ball_trial_quotient {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {c : E} {R r s σ : ℝ} (hR : 0 < R) (hr : 0 < r) (hs : 0 < s)
    (hσ : 0 < σ) (hσeq : σ = 1-1/r+1/s)
    (hinside : closedBall c (4*R) ⊆ Ω) {u : E → ℝ}
    (hP : RadialPower.ProjectionWeak.IsH01Poisson Ω
      (normalizedBallSource c (R*Real.exp (-(1/(2*σ))))) u)
    (huC : ContDiffOn ℝ 1 u Ω) (huc : ContinuousOn u (closure Ω))
    (huz : EqOn u (fun _ => 0) (frontier Ω))
    (hu : MemLp u (ENNReal.ofReal s) (volume.restrict Ω)) :
    0 < (eLpNorm u (ENNReal.ofReal s) (volume.restrict Ω)).toReal ∧
    (eLpNorm (normalizedBallSource c (R*Real.exp (-(1/(2*σ)))))
      (ENNReal.ofReal r) (volume.restrict Ω)).toReal /
      (eLpNorm u (ENNReal.ofReal s) (volume.restrict Ω)).toReal ≤
      4*Real.pi*Real.exp 1*σ*(Real.pi*R^2)^(-σ) := by
  have hL : 0 < 1/(2*σ) := by positivity
  have hε : 0 < R*Real.exp (-(1/(2*σ))) := by positivity
  have hεR : R*Real.exp (-(1/(2*σ))) ≤ R := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL.le)) hR.le
  have hsub : ball c (R*Real.exp (-(1/(2*σ)))) ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hinside
  have hl := exponential_ball_source_dirichlet_lower hΩ hb hR hL.le hinside hP huC huc huz
  have hd := ball_lower_realLpNorm hε hs (by positivity : 0 ≤ (1/(2*σ))/(2*Real.pi))
    hsub hu hl
  refine ⟨lt_of_lt_of_le (by positivity) hd,?_⟩
  have ht := ball_trial_norm_quotient hε hr hs hL hsub hu hl
  rw [← hσeq,optimized_ball_trial_factor hR hσ] at ht
  exact ht

end PlanarPDE.GreenQuotient



