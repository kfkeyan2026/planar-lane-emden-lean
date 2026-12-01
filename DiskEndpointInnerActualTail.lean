import DiskEndpointInnerLimitMass
import DiskEndpointInnerDominatedMoments
import DiskEndpointInnerCompactControl

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

/-- A convergent actual central parameter supplies its own common global
tail envelope, including when the parameter converges to zero. -/
theorem actual_source_envelope (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto (fun n => centralTau (z n)) atTop (𝓝 σ)) :
    ∃C : ℝ,0 < C ∧ ∀ᶠn in atTop,∀r≥0,
      powerSource (exponentQ (z n)) (centralZ (z n) r) ≤ C*(1+r)^(-(3:ℝ)) := by
  let b := EndpointRadial.globalSolution σ hσ
  obtain ⟨R,hR,_hlim,hflux⟩ := (actual_limit_mass_and_large_flux z hp hq hr hσ ht b).2.2
  refine ⟨Real.exp (3*Real.log R)*(2:ℝ)^(3:ℝ),by positivity,?_⟩
  filter_upwards [hflux] with n hn
  exact (actualNormalizedSolution (z n)).source_decay_of_flux
    (zero_lt_one.trans (z n).2.2) (centralTau_pos (z n)).le hR (by norm_num) hn

theorem actual_source_continuous (z : Exponents) :
    ContinuousOn (fun r => powerSource (exponentQ z) (centralZ z r)) (Ici 0) :=
  (powerSource_continuous (zero_lt_one.trans z.2.2)).comp_continuousOn
    (actualNormalizedSolution z).equation_z.continuous

/-- The literal log moment is bounded on every actual path, including
paths with oscillating central parameters. -/
theorem actual_centralK_eventually_bounded (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    ∃B : ℝ,0 < B ∧ ∀ᶠn in atTop,|centralK (z n)| ≤ B := by
  apply compact_parameter_eventual_bound (T:=8)
    ((actual_central_tau_eventually_bounded z hp hq hr).mono fun _ hn => ⟨hn.1.le,hn.2.le⟩)
  intro j hj σ hσ ht
  obtain ⟨C,hC,hbound⟩ := actual_source_envelope (z ∘ j) (hp.comp hj) (hq.comp hj)
    (hr.comp hj) hσ.1 ht
  refine ⟨∫r in Ioi 0,radialSourceWeight r*(C*(1+r)^(-(3:ℝ))),?_⟩
  filter_upwards [hbound] with n hn
  apply weighted_moment_bound (by norm_num : (2:ℝ)<3) hC.le
    (actual_source_continuous (z (j n))) Real.continuous_mul_log.continuousOn
    (fun r _ => powerSource_nonneg _ _) hn
  intro r hr0
  exact le_add_of_nonneg_left hr0

/-- Both literal moments converge to the moments of the same limiting
endpoint solution. All integrability and tail bounds are derived here. -/
theorem actual_central_moments_tendsto (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto (fun n => centralTau (z n)) atTop (𝓝 σ))
    (b : EndpointRadial.Solution σ) :
    Tendsto (fun n => centralJ (z n)) atTop (𝓝 (∫r in Ioi 0,r*Real.exp (b.z r))) ∧
    Tendsto (fun n => centralK (z n)) atTop (𝓝 (∫r in Ioi 0,r*Real.log r*Real.exp (b.z r))) ∧
    Tendsto (fun n => ∫r in Ioi 0,radialSourceWeight r*
      |powerSource (exponentQ (z n)) (centralZ (z n) r)-Real.exp (b.z r)|) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := actual_source_envelope z hp hq hr hσ ht
  have hlim (r : ℝ) (hr0 : 0 ≤ r) := joint_unweighted_z_source_tendsto _ _ _ hp hq
    (fun n => (centralTau_pos (z n)).le) hσ ht (fun n => actualNormalizedSolution (z n)) b hr0
  have hc : ∀ᶠn in atTop,ContinuousOn
      (fun r => powerSource (exponentQ (z n)) (centralZ (z n) r)) (Ici 0) :=
    Eventually.of_forall fun n => actual_source_continuous (z n)
  have hn (n : ℕ) (r : ℝ) (_hr : 0 ≤ r) := powerSource_nonneg (exponentQ (z n)) (centralZ (z n) r)
  refine ⟨?_,?_,?_⟩
  · apply dominated_moment_convergence (by norm_num : (2:ℝ)<3) hC.le hc hn hbound hlim continuousOn_id
    intro r hr0
    rw [id_eq,abs_of_nonneg hr0]
    exact radialSourceWeight_ge_self
  · apply dominated_moment_convergence (by norm_num : (2:ℝ)<3) hC.le hc hn hbound hlim
      Real.continuous_mul_log.continuousOn
    intro r hr0
    exact le_add_of_nonneg_left hr0
  · exact dominated_weighted_L1_convergence (by norm_num : (2:ℝ)<3) hC.le hc
      (Real.continuous_exp.comp_continuousOn b.equation_z.continuous) hn hbound hlim

end DiskEndpointInner
