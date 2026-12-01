import SourceCentralParameterUniform
import SourceCentralActual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def ratioParameterOffset (κ : ℝ) (z : (ℝ×ℝ)×ℝ) : (ℝ×ℝ)×ℝ :=
  ((z.1.1,κ+z.1.2),z.2)

theorem ratioParameterOffset_contDiff (κ : ℝ) (N : ℕ) :
    ContDiff ℝ N (ratioParameterOffset κ) :=
  (contDiff_fst.fst.prodMk (contDiff_const.add contDiff_fst.snd)).prodMk contDiff_snd

def Solution.ratioCentralJointChartV {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) (z : (ℝ×ℝ)×ℝ) : ComplexPotentialData.SquaredProfileParameter :=
  sol.ratioCentralPotentialChartV hs (κ+z.1.2) (z.1.1,z.2)
def Solution.ratioCentralJointChartU {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) (z : (ℝ×ℝ)×ℝ) : ComplexPotentialData.SquaredProfileParameter :=
  sol.ratioCentralPotentialChartU hs (κ+z.1.2) (z.1.1,z.2)

theorem Solution.ratioCentralJointCharts_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ContDiffAt ℝ N (sol.ratioCentralJointChartV hs κ) 0 ∧
      ContDiffAt ℝ N (sol.ratioCentralJointChartU hs κ) 0 := by
  have hoff := (ratioParameterOffset_contDiff κ N).contDiffAt (x := 0)
  have hbase : ratioParameterOffset κ 0=((0,κ),0) := by ext <;> simp [ratioParameterOffset]
  have hbranch : ContDiffAt ℝ N
      (fun z : (ℝ×ℝ)×ℝ => sol.ratioSquaredBranch hs (κ+z.1.2) (z.1.1,z.2)) 0 := by
    have h := sol.ratioSquaredBranch_joint_contDiffAt hs N hκ
    rw [← hbase] at h
    exact h.comp 0 hoff
  have hcoord : ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => z.1.1/Real.sqrt (κ+z.1.2)) 0 := by
    have h := squaredRatioCoordinate_contDiffAt N hκ
    rw [← hbase] at h
    exact (h.comp 0 hoff).fst.snd
  exact ⟨contDiffAt_fst.fst.prodMk hbranch.snd,hcoord.prodMk hbranch.fst⟩

theorem Solution.ratioCentralJointCharts_zero {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    sol.ratioCentralJointChartV hs κ 0=0 ∧ sol.ratioCentralJointChartU hs κ 0=0 := by
  simpa [Solution.ratioCentralJointChartV,Solution.ratioCentralJointChartU,Prod.zero_eq_mk] using
    sol.ratioCentralPotentialCharts_zero hs κ

theorem Solution.ratioCentralJointCharts_source_even {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    (∀ᶠ z : (ℝ×ℝ)×ℝ in 𝓝 0, ∀ r : Ioi (0:ℝ),
      (sol.complexPotentialDataV hs).squaredSource
        (sol.ratioCentralJointChartV hs κ ((-z.1.1,z.1.2),z.2)) r=
      (sol.complexPotentialDataV hs).squaredSource (sol.ratioCentralJointChartV hs κ z) r) ∧
    (∀ᶠ z : (ℝ×ℝ)×ℝ in 𝓝 0, ∀ r : Ioi (0:ℝ),
      (sol.complexPotentialDataU hs).squaredSource
        (sol.ratioCentralJointChartU hs κ ((-z.1.1,z.1.2),z.2)) r=
      (sol.complexPotentialDataU hs).squaredSource (sol.ratioCentralJointChartU hs κ z) r) := by
  have hbase : ratioParameterOffset κ 0=((0,κ),0) := by ext <;> simp [ratioParameterOffset]
  have hc : ContinuousAt (fun z : (ℝ×ℝ)×ℝ => squaredRatioCoordinate (ratioParameterOffset κ z)) 0 := by
    have h := (squaredRatioCoordinate_contDiffAt 0 hκ).continuousAt
    rw [← hbase] at h
    exact h.comp (ratioParameterOffset_contDiff κ 0).continuous.continuousAt
  have ht : Tendsto (fun z : (ℝ×ℝ)×ℝ => squaredRatioCoordinate (ratioParameterOffset κ z))
      (𝓝 0) (𝓝 0) := by
    simpa only [hbase,squaredRatioCoordinate_base] using hc.tendsto
  have he : ∀ᶠ z : (ℝ×ℝ)×ℝ in 𝓝 0,
      sol.ratioSquaredBranch hs (κ+z.1.2) (-z.1.1,z.2)=
        sol.ratioSquaredBranch hs (κ+z.1.2) (z.1.1,z.2) := by
    filter_upwards [ht.eventually (sol.squaredBranch_even_both hs)] with z hz
    simpa only [squaredRatioCoordinate,ratioParameterOffset,Solution.ratioSquaredBranch,neg_div] using hz
  constructor <;> filter_upwards [he] with z hz <;> intro r
  · simp only [Solution.ratioCentralJointChartV,Solution.ratioCentralPotentialChartV,
      ComplexPotentialData.squaredSource,hz,neg_sq]
  · simp only [Solution.ratioCentralJointChartU,Solution.ratioCentralPotentialChartU,
      ComplexPotentialData.squaredSource,hz,neg_div,neg_sq]

/-- A single positive radius and constant control both actual central-source
remainders for every nearby positive ratio and central shift. -/
theorem Solution.ratioCentralSources_parameter_uniform_L1_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ b < κ₀ ∧
      ∀ κ : ℝ, |κ-κ₀| ≤ b → ∀ τ : ℝ, |τ| ≤ b → ∀ ρ ∈ Icc 0 (b^2),
        (sol.complexPotentialDataV hs).CentralL1QuadraticBound
          (sol.ratioCentralPotentialChartV hs κ) C τ ρ ∧
        (sol.complexPotentialDataU hs).CentralL1QuadraticBound
          (sol.ratioCentralPotentialChartU hs κ) C τ ρ := by
  obtain ⟨K,η₀,C₀,hK,hη₀,hU,hV,hupperU,hupperV⟩ := sol.actual_squaredPotential_jet_envelope_data hs
  obtain ⟨bV,CV,hbV,hCV,hVb⟩ := (sol.complexPotentialDataV hs).centralSource_parameter_uniform_L1_remainder
    hK hV hη₀ hupperV (sol.ratioCentralJointCharts_contDiffAt hs hκ₀ 5).1
    (sol.ratioCentralJointCharts_zero hs κ₀).1 (sol.ratioCentralJointCharts_source_even hs hκ₀).1
  obtain ⟨bU,CU,hbU,hCU,hUb⟩ := (sol.complexPotentialDataU hs).centralSource_parameter_uniform_L1_remainder
    hK hU hη₀ hupperU (sol.ratioCentralJointCharts_contDiffAt hs hκ₀ 5).2
    (sol.ratioCentralJointCharts_zero hs κ₀).2 (sol.ratioCentralJointCharts_source_even hs hκ₀).2
  let b := min (min bV bU) (κ₀/2)
  have hb : 0 < b := lt_min (lt_min hbV hbU) (half_pos hκ₀)
  have hbV' : b ≤ bV := (min_le_left _ _).trans (min_le_left _ _)
  have hbU' : b ≤ bU := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨b,CV+CU,hb,add_pos hCV hCU,(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro κ hκ τ hτ ρ hρ
  have hv := hVb (κ-κ₀) (by simpa only [Real.norm_eq_abs] using hκ.trans hbV')
    τ (hτ.trans hbV') ρ ⟨hρ.1,hρ.2.trans (pow_le_pow_left₀ hb.le hbV' 2)⟩
  have hu := hUb (κ-κ₀) (by simpa only [Real.norm_eq_abs] using hκ.trans hbU')
    τ (hτ.trans hbU') ρ ⟨hρ.1,hρ.2.trans (pow_le_pow_left₀ hb.le hbU' 2)⟩
  have heV : RadialPower.middleParameterSlice (sol.ratioCentralJointChartV hs κ₀) (κ-κ₀)=
      sol.ratioCentralPotentialChartV hs κ := by
    funext z
    simp [RadialPower.middleParameterSlice,Solution.ratioCentralJointChartV]
  have heU : RadialPower.middleParameterSlice (sol.ratioCentralJointChartU hs κ₀) (κ-κ₀)=
      sol.ratioCentralPotentialChartU hs κ := by
    funext z
    simp [RadialPower.middleParameterSlice,Solution.ratioCentralJointChartU]
  rw [heV] at hv
  rw [heU] at hu
  exact ⟨hv.mono (by linarith),hu.mono (by linarith)⟩

end RadialShooting

#print axioms RadialShooting.ratioParameterOffset
#print axioms RadialShooting.ratioParameterOffset_contDiff
#print axioms RadialShooting.Solution.ratioCentralJointChartV
#print axioms RadialShooting.Solution.ratioCentralJointChartU
#print axioms RadialShooting.Solution.ratioCentralJointCharts_contDiffAt
#print axioms RadialShooting.Solution.ratioCentralJointCharts_zero
#print axioms RadialShooting.Solution.ratioCentralJointCharts_source_even
#print axioms RadialShooting.Solution.ratioCentralSources_parameter_uniform_L1_remainder
