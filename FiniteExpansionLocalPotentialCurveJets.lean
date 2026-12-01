import FiniteExpansionPotentialEnvelopes
import FiniteExpansionComposedIntegralJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

/-- Exact all-order differentiation after a smooth local curve through zero. -/
theorem squaredPotential_local_curve_iteratedDeriv (d : ComplexPotentialData) (N : ℕ)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    : ∃ ε : ℝ, 0 < ε ∧ ∀ {γ : ℝ → SquaredProfileParameter} {x : ℝ},
      ContDiffAt ℝ N γ x → ‖γ x‖ < ε → ∀ {n : ℕ}, n ≤ N →
      Integrable (fun r => iteratedDeriv n (fun t => d.squaredPotentialIntegrand (γ t) r) x)
        positiveRadiusMeasure ∧
      iteratedDeriv n (fun t => d.squaredPotential (γ t)) x=
        ∫ r, iteratedDeriv n (fun t => d.squaredPotentialIntegrand (γ t) r) x ∂positiveRadiusMeasure := by
  classical
  obtain ⟨ε,hε,_,hN,hG⟩ := d.squaredPotential_jet_envelopes (N+1) hK hbase hη₀ hupper
  refine ⟨ε,hε,?_⟩
  intro γ x hγ hx n hn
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
  have hγball : γ x ∈ Metric.ball (0:SquaredProfileParameter) ε := by
    simpa only [Metric.mem_ball,dist_zero_right] using hx
  have hh := RadialPower.iteratedDeriv_composed_integral_of_directional_dominated_jets
    positiveRadiusMeasure N Metric.isOpen_ball (convex_ball 0 ε) d.squaredPotentialIntegrand
    (fun r => d.squaredPotentialIntegrand_contDiffOn_ball (N+1) hε hN r) hA G hGi hb hγ hγball hn
  have he : (fun t => ∫ r, d.squaredPotentialIntegrand (γ t) r ∂positiveRadiusMeasure) =
      (fun t => d.squaredPotential (γ t)) := funext (fun t => (d.squaredPotential_integral_real (γ t)).symm)
  rw [he] at hh
  exact hh

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredPotential_local_curve_iteratedDeriv
