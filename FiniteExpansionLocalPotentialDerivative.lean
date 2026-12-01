import FiniteExpansionLocalPotentialCurveJets
import FiniteExpansionProfileJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem squaredSource_curve_deriv_continuousOn (d : ComplexPotentialData)
    {γ : ℝ → SquaredProfileParameter} {x : ℝ} (hγ : DifferentiableAt ℝ γ x)
    (hx : (γ x).1^2 < 1) :
    ContinuousOn (fun r => deriv (fun τ => d.squaredSource (γ τ) r) x) (Ici 0) := by
  have hc := d.squaredSource_directionalJet_continuousOn 1 (by simpa using hx)
    (fun _ => deriv γ x)
  apply hc.congr
  intro r hr
  dsimp only
  rw [iteratedFDeriv_one_apply]
  exact ((d.squaredSource_parameter_contDiffAt 1 r (by simpa using hx)).differentiableAt
    (by norm_num) |>.hasFDerivAt.comp_hasDerivAt x hγ.hasDerivAt).deriv

/-- At every point of a common parameter ball, the genuine curve derivative
of the Banach potential is the potential of the genuine source derivative. -/
theorem squaredPotential_local_deriv (d : ComplexPotentialData)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {γ : ℝ → SquaredProfileParameter} {x : ℝ},
      ContDiffAt ℝ 1 γ x → ‖γ x‖ < ε →
      deriv (fun t => d.squaredPotential (γ t)) x=
        d.banachPotential (fun r => Complex.ofReal (deriv (fun t => d.squaredSource (γ t) r) x)) := by
  obtain ⟨ε,hε,hh⟩ := d.squaredPotential_local_curve_iteratedDeriv 1 hK hbase hη₀ hupper
  refine ⟨min ε (1/2),lt_min hε (by norm_num),?_⟩
  intro γ x hγ hx
  have hx' : ‖γ x‖ < ε := hx.trans_le (min_le_left _ _)
  have hs : (γ x).1^2 < 1 := by
    have hnorm : |(γ x).1| < 1/2 := (norm_fst_le (γ x)).trans_lt
      (hx.trans_le (min_le_right _ _))
    nlinarith [sq_abs (γ x).1,abs_nonneg (γ x).1]
  have hj := (hh hγ hx' (n := 1) le_rfl).2
  simp only [iteratedDeriv_one] at hj
  rw [hj]
  unfold banachPotential
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  have hc : DifferentiableAt ℝ (fun t => d.squaredSource (γ t) r) x :=
    ((d.squaredSource_parameter_contDiffAt 1 r (by simpa using hs)).comp x hγ).differentiableAt
      (by norm_num)
  change deriv (fun t => d.squaredSource (γ t) r • d.positiveKernel r) x =
    (deriv (fun t => d.squaredSource (γ t) r) x) • d.positiveKernel r
  rw [deriv_smul_const hc]

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredSource_curve_deriv_continuousOn
#print axioms RadialShooting.ComplexPotentialData.squaredPotential_local_deriv
