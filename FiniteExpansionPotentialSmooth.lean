import FiniteExpansionPotentialEnvelopes
import FiniteExpansionWeakDominatedJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

/-- The true nonlinear potential is C^N in the signed square-root parameter
and in the entire bounded profile. Only scalar envelopes and fixed-direction
integrability are used to differentiate the integral. -/
theorem squaredPotential_contDiffAt_zero (d : ComplexPotentialData) (N : ℕ)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀) :
    ContDiffAt ℝ N d.squaredPotential 0 := by
  classical
  obtain ⟨ε,hε,_,hN,hG⟩ := d.squaredPotential_jet_envelopes (N+1) hK hbase hη₀ hupper
  let G : ℕ → Ioi (0:ℝ) → ℝ := fun n => if hn : n ≤ N+1 then (hG n hn).choose else 0
  have hGi (n : ℕ) (hn : n ≤ N+1) : Integrable (G n) positiveRadiusMeasure := by
    simpa only [G,dif_pos hn] using (hG n hn).choose_spec.1
  have hpN (n : ℕ) (hn : n ≤ N+1) (p : SquaredProfileParameter)
      (hp : p ∈ Metric.ball 0 ε) : (n:ℝ)*p.1^2 < 1 := by
    have hp' : ‖p‖ < ε := by simpa only [Metric.mem_ball,dist_zero_right] using hp
    have ht : |p.1| ≤ ε := (norm_fst_le p).trans hp'.le
    have ht2 : p.1^2 ≤ ε^2 := by nlinarith [sq_abs p.1,abs_nonneg p.1]
    exact (mul_le_mul (by exact_mod_cast hn) ht2 (sq_nonneg p.1)
      (by positivity : (0:ℝ)≤N+1)).trans_lt (by exact_mod_cast hN)
  have hA (n : ℕ) (hn : n ≤ N) (p : SquaredProfileParameter)
      (hp : p ∈ Metric.ball 0 ε) (v : Fin n → SquaredProfileParameter) :
      Integrable (fun r : Ioi (0:ℝ) =>
        iteratedFDeriv ℝ n (fun q => d.squaredPotentialIntegrand q r) p v)
          positiveRadiusMeasure := by
    have hn' : n ≤ N+1 := by omega
    have hp' : ‖p‖ ≤ ε := by
      exact (show ‖p‖ < ε by simpa only [Metric.mem_ball,dist_zero_right] using hp).le
    simpa only [d.squaredPotentialIntegrandJet_eq n (hpN n hn' p hp)] using
      ((hG n hn').choose_spec.2.2 p hp').2 v
  have hb (n : ℕ) (hn : n ≤ N+1) : ∀ᵐ r ∂positiveRadiusMeasure,
      ∀ p ∈ Metric.ball (0:SquaredProfileParameter) ε,
        ‖iteratedFDeriv ℝ n (fun q => d.squaredPotentialIntegrand q r) p‖ ≤ G n r := by
    apply Eventually.of_forall
    intro r p hp
    have hp' : ‖p‖ ≤ ε := by
      exact (show ‖p‖ < ε by simpa only [Metric.mem_ball,dist_zero_right] using hp).le
    rw [d.squaredPotentialIntegrandJet_eq n (hpN n hn p hp)]
    simpa only [G,dif_pos hn] using ((hG n hn).choose_spec.2.2 p hp').1 r
  have hh := RadialPower.contDiffOn_integral_of_directional_dominated_jets
    positiveRadiusMeasure N Metric.isOpen_ball (convex_ball 0 ε) d.squaredPotentialIntegrand
    (fun r => d.squaredPotentialIntegrand_contDiffOn_ball (N+1) hε hN r) hA G hGi hb
  have he : (fun p => ∫ r, d.squaredPotentialIntegrand p r ∂positiveRadiusMeasure) =
      d.squaredPotential := funext (fun p => (d.squaredPotential_integral_real p).symm)
  rw [he] at hh
  exact hh.contDiffAt (Metric.ball_mem_nhds 0 hε)

end RadialShooting.ComplexPotentialData

namespace RadialShooting

theorem Solution.actual_squaredPotentials_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (N : ℕ) :
    ContDiffAt ℝ N (sol.complexPotentialDataU hs).squaredPotential 0 ∧
      ContDiffAt ℝ N (sol.complexPotentialDataV hs).squaredPotential 0 := by
  obtain ⟨K,η₀,C₀,hK,hη₀,hU,hV,hupperU,hupperV⟩ :=
    sol.actual_squaredPotential_jet_envelope_data hs
  exact ⟨(sol.complexPotentialDataU hs).squaredPotential_contDiffAt_zero N hK hU hη₀ hupperU,
    (sol.complexPotentialDataV hs).squaredPotential_contDiffAt_zero N hK hV hη₀ hupperV⟩

end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.squaredPotential_contDiffAt_zero
#print axioms RadialShooting.Solution.actual_squaredPotentials_contDiffAt
