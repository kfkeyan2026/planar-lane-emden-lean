import FiniteExpansionPotentialCurveJets
import FiniteExpansionBranchSourceVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem squaredPotential_half_second_deriv (d : ComplexPotentialData)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {γ : ℝ → SquaredProfileParameter} (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0=0)
    {Z : ℝ → ℝ}
    (hZ : ∀ r > 0, (1/2:ℝ)*iteratedDeriv 2 (fun t => d.squaredSource (γ t) r) 0=Z r) :
    (1/2:ℝ) • iteratedDeriv 2 (fun t => d.squaredPotential (γ t)) 0=
      d.banachPotential (fun r => (Z r:ℂ)) := by
  have hh := d.squaredPotential_curve_iteratedDeriv 2 hK hbase hη₀ hupper hγ hγ0 (n := 2) le_rfl
  rw [hh.2,←integral_smul]
  unfold banachPotential
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  have hc : ContDiffAt ℝ 2 (fun t => d.squaredSource (γ t) r) 0 := by
    have hs : ContDiffAt ℝ 2 (fun p => d.squaredSource p r) (γ 0) := by
      rw [hγ0]
      exact d.squaredSource_parameter_contDiffAt 2 r (by norm_num)
    exact hs.comp 0 hγ
  change (1/2:ℝ) • iteratedDeriv 2 (fun t => d.squaredSource (γ t) r • d.positiveKernel r) 0 = _
  rw [iteratedDeriv_smul_const hc,←mul_smul,hZ r r.property]
  ext R
  simp

end RadialShooting.ComplexPotentialData

namespace RadialShooting

def Solution.ratioPotentialCurveV {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ t : ℝ) : ComplexPotentialData.SquaredProfileParameter :=
  (t,(sol.ratioSquaredBranch hs κ (t,0)).2)

def Solution.ratioPotentialCurveU {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ t : ℝ) : ComplexPotentialData.SquaredProfileParameter :=
  (t/Real.sqrt κ,(sol.ratioSquaredBranch hs κ (t,0)).1)

theorem Solution.ratioPotentialCurves_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) (N : ℕ) :
    ContDiffAt ℝ N (sol.ratioPotentialCurveV hs κ) 0 ∧
      ContDiffAt ℝ N (sol.ratioPotentialCurveU hs κ) 0 := by
  exact ⟨contDiffAt_id.prodMk (sol.ratioSignedCurve_contDiffAt hs κ N).snd,
    (contDiffAt_id.div_const _).prodMk (sol.ratioSignedCurve_contDiffAt hs κ N).fst⟩

theorem Solution.ratioPotentialCurves_zero {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    sol.ratioPotentialCurveV hs κ 0=0 ∧ sol.ratioPotentialCurveU hs κ 0=0 := by
  have hz : sol.ratioSquaredBranch hs κ ((0:ℝ),0)=0 := sol.ratioSquaredBranch_zero hs κ
  constructor <;> ext <;> simp [Solution.ratioPotentialCurveV,Solution.ratioPotentialCurveU,hz]

theorem Solution.ratioPotentialV_half_second_deriv {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    (1/2:ℝ) • iteratedDeriv 2 (fun t => (sol.complexPotentialDataV hs).squaredPotential
        (sol.ratioPotentialCurveV hs κ t)) 0=
      (sol.complexPotentialDataV hs).banachPotential (fun r =>
        ((Real.exp (sol.v r)*(weightedProfileReal (sol.complexPotentialDataV hs)
          (sol.ratioBranchCoefficient hs κ).2 r-sol.v r^2/2):ℝ):ℂ)) := by
  obtain ⟨K,η₀,C₀,hK,hη₀,_,hV,_,hupperV⟩ := sol.actual_squaredPotential_jet_envelope_data hs
  exact (sol.complexPotentialDataV hs).squaredPotential_half_second_deriv hK hV hη₀ hupperV
    (sol.ratioPotentialCurves_contDiffAt hs κ 2).1 (sol.ratioPotentialCurves_zero hs κ).1
    (fun r _ => sol.ratioSourceV_half_second_deriv hs κ r)

theorem Solution.ratioPotentialU_half_second_deriv {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    (1/2:ℝ) • iteratedDeriv 2 (fun t => (sol.complexPotentialDataU hs).squaredPotential
        (sol.ratioPotentialCurveU hs κ t)) 0=
      (sol.complexPotentialDataU hs).banachPotential (fun r =>
        ((Real.exp (sol.u r)*(weightedProfileReal (sol.complexPotentialDataU hs)
          (sol.ratioBranchCoefficient hs κ).1 r-sol.u r^2/(2*κ)):ℝ):ℂ)) := by
  obtain ⟨K,η₀,C₀,hK,hη₀,hU,_,hupperU,_⟩ := sol.actual_squaredPotential_jet_envelope_data hs
  exact (sol.complexPotentialDataU hs).squaredPotential_half_second_deriv hK hU hη₀ hupperU
    (sol.ratioPotentialCurves_contDiffAt hs κ 2).2 (sol.ratioPotentialCurves_zero hs κ).2
    (fun r _ => sol.ratioSourceU_half_second_deriv hs hκ r)

end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.squaredPotential_half_second_deriv
#print axioms RadialShooting.Solution.ratioPotentialV_half_second_deriv
#print axioms RadialShooting.Solution.ratioPotentialU_half_second_deriv
