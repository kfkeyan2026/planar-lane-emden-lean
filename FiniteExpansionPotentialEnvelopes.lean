import FiniteExpansionPotentialJets
import FiniteExpansionPerturbedUpper
import FiniteExpansionCorrectorForcing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

/-- Actual pointwise jets on one Banach ball admit integrable norm envelopes,
and each fixed-direction section is integrable. No operator-valued
measurability of the evaluation family is asserted. -/
theorem squaredPotential_jet_envelopes (d : ComplexPotentialData) (N : ℕ)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ d.radius ∧ (N:ℝ)*ε^2 < 1 ∧
      ∀ n ≤ N, ∃ G : Ioi (0:ℝ) → ℝ,
        Integrable G positiveRadiusMeasure ∧ (∀ r, 0 ≤ G r) ∧
        ∀ p : SquaredProfileParameter, ‖p‖ ≤ ε →
          (∀ r, ‖d.squaredPotentialIntegrandJet n p r‖ ≤ G r) ∧
          (∀ h, Integrable (fun r => d.squaredPotentialIntegrandJet n p r h)
            positiveRadiusMeasure) := by
  have hW : ∀ r > 0, 1 ≤ globalLogWeight d.B r := fun r hr =>
    (radialLogWeight_ge_one hr.le).trans
      (globalLogWeight_comparable d.B_nonneg d.B_integrable hr.le).1
  obtain ⟨δ,η,hδ,hη,_,hN,hG⟩ :=
    RadialPower.squaredParameterSource_uniform_weighted_jet_envelope N C₀ hK d.radius_pos
      hW hbase d.moments
  let ε := min δ (min η (min η₀ d.radius))
  have he : 0 < ε := lt_min hδ (lt_min hη (lt_min hη₀ d.radius_pos))
  have hed : ε ≤ δ := min_le_left _ _
  have heη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have heη₀ : ε ≤ η₀ := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have her : ε ≤ d.radius := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hNe : (N:ℝ)*ε^2 < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hed 2) (Nat.cast_nonneg N)).trans_lt hN
  refine ⟨ε,he,her,hNe,?_⟩
  intro n hn
  obtain ⟨G,hGi,hG0,hGb⟩ := hG n
  refine ⟨fun r => radialSourceWeight r*G r,
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hGi,
    fun r => mul_nonneg (radialSourceWeight_nonneg r.property.le) (hG0 r r.property),?_⟩
  intro p hp
  have hpt : |p.1| ≤ ε := (norm_fst_le p).trans hp
  have hpy : ‖p.2‖ ≤ ε := (norm_snd_le p).trans hp
  have hpn : (n:ℝ)*p.1^2 < 1 := by
    have ht : p.1^2 ≤ ε^2 := by nlinarith [sq_abs p.1,abs_nonneg p.1]
    exact (mul_le_mul (by exact_mod_cast hn) ht (sq_nonneg p.1)
      (Nat.cast_nonneg N)).trans_lt hNe
  have hv : ∀ r > 0, |(profileExtend p.2 r).re| ≤ η := by
    intro r _
    exact ((Complex.abs_re_le_norm _).trans (profileExtend_norm p.2 r)).trans (hpy.trans heη)
  have hu : ∀ r > 0, d.base r+globalLogWeight d.B r*(profileExtend p.2 r).re ≤ C₀ := by
    intro r hr
    have hv' := ((Complex.re_le_norm _).trans (profileExtend_norm p.2 r)).trans (hpy.trans heη₀)
    have hm := mul_le_mul_of_nonneg_left hv' (globalLogWeight_pos d.B hr.le).le
    nlinarith [hupper r hr]
  have hb : ∀ r > 0,
      ‖iteratedFDeriv ℝ n RadialPower.squaredParameterSource (p.1,d.powerArgument p.2 r)‖*
        (globalLogWeight d.B r)^n ≤ G r := by
    intro r hr
    exact hGb (fun r => (profileExtend p.2 r).re) hv hu n hn p.1 (hpt.trans hed) r hr
  refine ⟨?_,fun h => d.squaredPotentialIntegrandJet_direction_integrable n hpn hGi hb h⟩
  intro r
  exact (d.squaredPotentialIntegrandJet_norm n hpn r).trans
    (mul_le_mul_of_nonneg_left (hb r r.property) (radialSourceWeight_nonneg r.property.le))

theorem squaredPotentialIntegrand_contDiffOn_ball (d : ComplexPotentialData) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hN : (N:ℝ)*ε^2 < 1) (r : Ioi (0:ℝ)) :
    ContDiffOn ℝ N (fun p => d.squaredPotentialIntegrand p r) (Metric.ball 0 ε) := by
  intro p hp
  have hp' : ‖p‖ < ε := by simpa only [Metric.mem_ball,dist_zero_right] using hp
  have ht : |p.1| ≤ ε := (norm_fst_le p).trans hp'.le
  have ht2 : p.1^2 ≤ ε^2 := by nlinarith [sq_abs p.1,abs_nonneg p.1]
  have hpn := (mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg N)).trans_lt hN
  exact ((d.squaredSource_parameter_contDiffAt N r hpn).smul contDiffAt_const).contDiffWithinAt

end RadialShooting.ComplexPotentialData

namespace RadialShooting

theorem Solution.actual_squaredPotential_jet_envelope_data {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol) :
    ∃ K η₀ C₀ : ℝ, 0 ≤ K ∧ 0 < η₀ ∧
      (∀ r > 0, |sol.u r| ≤ K*globalLogWeight sol.sourceMajorant r) ∧
      (∀ r > 0, |sol.v r| ≤ K*globalLogWeight sol.sourceMajorant r) ∧
      (∀ r > 0, sol.u r+η₀*globalLogWeight sol.sourceMajorant r ≤ C₀) ∧
      (∀ r > 0, sol.v r+η₀*globalLogWeight sol.sourceMajorant r ≤ C₀) := by
  obtain ⟨K,hK,hb⟩ := sol.profile_logarithmic_bound hs
  obtain ⟨η₀,C₀,hη₀,hu⟩ := sol.small_global_weight_perturbations_bounded hs
  have hsum (r : ℝ) (hr : 0 < r) :
      |sol.u r|+|sol.v r| ≤ K*globalLogWeight sol.sourceMajorant r :=
    (hb r hr.le).trans (mul_le_mul_of_nonneg_left
      (globalLogWeight_comparable (fun t _ => sol.sourceMajorant_nonneg t)
        (sol.sourceMajorant_integrable hs) hr.le).1 hK.le)
  exact ⟨K,η₀,C₀,hK.le,hη₀,
    fun r hr => (le_add_of_nonneg_right (abs_nonneg _)).trans (hsum r hr),
    fun r hr => (le_add_of_nonneg_left (abs_nonneg _)).trans (hsum r hr),
    fun r hr => (hu r hr.le).1,fun r hr => (hu r hr.le).2⟩

end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.squaredPotential_jet_envelopes
#print axioms RadialShooting.ComplexPotentialData.squaredPotentialIntegrand_contDiffOn_ball
#print axioms RadialShooting.Solution.actual_squaredPotential_jet_envelope_data
