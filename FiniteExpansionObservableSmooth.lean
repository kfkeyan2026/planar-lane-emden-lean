import FiniteExpansionSourceJetEnvelopes
import FiniteExpansionWeakIntegralJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A true half-line source observable with a continuous Banach-valued
kernel dominated by the radial mass/log-moment weight. -/
def squaredObservable (d : ComplexPotentialData) (k : Ioi (0:ℝ) → E)
    (p : SquaredProfileParameter) : E :=
  ∫ r, d.squaredSource p r • k r ∂positiveRadiusMeasure

theorem squaredObservable_contDiffAt_zero (d : ComplexPotentialData) (N : ℕ)
    (k : Ioi (0:ℝ) → E) (hk : Continuous k)
    (hknorm : ∀ r, ‖k r‖ ≤ radialSourceWeight r)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀) :
    ContDiffAt ℝ N (d.squaredObservable k) 0 := by
  classical
  obtain ⟨ε,hε,_,hN,hG⟩ := d.squaredSource_jet_envelopes (N+1) hK hbase hη₀ hupper
  let G : ℕ → Ioi (0:ℝ) → ℝ := fun n => if hn : n ≤ N+1 then (hG n hn).choose else 0
  let F : SquaredProfileParameter → Ioi (0:ℝ) → E := fun p r => d.squaredSource p r • k r
  have hGi (n : ℕ) (hn : n ≤ N+1) : Integrable (G n) positiveRadiusMeasure := by
    simpa only [G,dif_pos hn] using (hG n hn).choose_spec.1
  have hpN (n : ℕ) (hn : n ≤ N+1) (p : SquaredProfileParameter)
      (hp : p ∈ Metric.ball 0 ε) : (n:ℝ)*p.1^2 < 1 := by
    have hp' : ‖p‖ < ε := by simpa only [Metric.mem_ball,dist_zero_right] using hp
    have ht : |p.1| ≤ ε := (norm_fst_le p).trans hp'.le
    have ht2 : p.1^2 ≤ ε^2 := by nlinarith [sq_abs p.1,abs_nonneg p.1]
    exact (mul_le_mul (by exact_mod_cast hn) ht2 (sq_nonneg p.1)
      (by positivity : (0:ℝ)≤N+1)).trans_lt (by exact_mod_cast hN)
  have hjet (n : ℕ) (hn : n ≤ N+1) (p : SquaredProfileParameter)
      (hp : p ∈ Metric.ball 0 ε) (r : Ioi (0:ℝ)) :
      iteratedFDeriv ℝ n (fun q => F q r) p=
        (iteratedFDeriv ℝ n (fun q => d.squaredSource q r) p).smulRight (k r) := by
    dsimp only [F]
    rw [iteratedFDeriv_smul_const_apply (d.squaredSource_parameter_contDiffAt n r (hpN n hn p hp))]
    ext h
    rfl
  have hbound (n : ℕ) (hn : n ≤ N+1) (p : SquaredProfileParameter)
      (hp : p ∈ Metric.ball 0 ε) (r : Ioi (0:ℝ)) :
      ‖iteratedFDeriv ℝ n (fun q => F q r) p‖ ≤ G n r := by
    rw [hjet n hn p hp r,ContinuousMultilinearMap.norm_smulRight]
    have hb := (hG n hn).choose_spec.2.2 p
      (show ‖p‖ ≤ ε from (show ‖p‖ < ε by simpa only [Metric.mem_ball,dist_zero_right] using hp).le) r
    calc
      _ ≤ ‖iteratedFDeriv ℝ n (fun q => d.squaredSource q r) p‖*radialSourceWeight r :=
        mul_le_mul_of_nonneg_left (hknorm r) (norm_nonneg _)
      _ ≤ G n r := by simpa only [G,dif_pos hn,mul_comm] using hb
  have hA (n : ℕ) (hn : n ≤ N) (p : SquaredProfileParameter)
      (hp : p ∈ Metric.ball 0 ε) (v : Fin n → SquaredProfileParameter) :
      Integrable (fun r => iteratedFDeriv ℝ n (fun q => F q r) p v) positiveRadiusMeasure := by
    have hn' : n ≤ N+1 := by omega
    have hm : AEStronglyMeasurable
        (fun r => iteratedFDeriv ℝ n (fun q => F q r) p v) positiveRadiusMeasure := by
      have hsc : Continuous (fun r : Ioi (0:ℝ) =>
          iteratedFDeriv ℝ n (fun q => d.squaredSource q r) p v) :=
        (d.squaredSource_directionalJet_continuousOn n (hpN n hn' p hp) v).comp_continuous
          continuous_subtype_val (fun r => (show 0 < (r:ℝ) from r.property).le)
      have hc := (hsc.smul hk).aestronglyMeasurable (μ := positiveRadiusMeasure)
      convert hc using 1
      funext r
      rw [hjet n hn' p hp r]
      rfl
    apply ((hGi n hn').mul_const (∏ i, ‖v i‖)).mono' hm
    apply Eventually.of_forall
    intro r
    exact (iteratedFDeriv ℝ n (fun q => F q r) p).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (hbound n hn' p hp r)
        (Finset.prod_nonneg (fun i _ => norm_nonneg (v i))))
  have hF : ∀ r, ContDiffOn ℝ (N+1) (fun p => F p r) (Metric.ball 0 ε) := by
    intro r p hp
    exact ((d.squaredSource_parameter_contDiffAt (N+1) r (hpN (N+1) le_rfl p hp)).smul
      contDiffAt_const).contDiffWithinAt
  have hh := RadialPower.contDiffOn_integral_of_directional_dominated_jets
    positiveRadiusMeasure N Metric.isOpen_ball (convex_ball 0 ε) F hF hA G hGi
    (fun n hn => Eventually.of_forall (fun r p hp => hbound n hn p hp r))
  exact hh.contDiffAt (Metric.ball_mem_nhds 0 hε)

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredObservable
#print axioms RadialShooting.ComplexPotentialData.squaredObservable_contDiffAt_zero
