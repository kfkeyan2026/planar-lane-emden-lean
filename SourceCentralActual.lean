import SourceCentralL1
import FiniteExpansionBranchSourceRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def Solution.ratioCentralPotentialChartV {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) (z : ℝ×ℝ) : ComplexPotentialData.SquaredProfileParameter :=
  (z.1,(sol.ratioSquaredBranch hs κ z).2)
def Solution.ratioCentralPotentialChartU {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) (z : ℝ×ℝ) : ComplexPotentialData.SquaredProfileParameter :=
  (z.1/Real.sqrt κ,(sol.ratioSquaredBranch hs κ z).1)

theorem Solution.ratioCentralPotentialCharts_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) (N : ℕ) :
    ContDiffAt ℝ N (sol.ratioCentralPotentialChartV hs κ) 0 ∧
      ContDiffAt ℝ N (sol.ratioCentralPotentialChartU hs κ) 0 :=
  ⟨contDiffAt_fst.prodMk (sol.ratioSquaredBranch_contDiffAt hs N κ).snd,
    (contDiffAt_fst.div_const _).prodMk (sol.ratioSquaredBranch_contDiffAt hs N κ).fst⟩

theorem Solution.ratioCentralPotentialCharts_zero {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    sol.ratioCentralPotentialChartV hs κ 0=0 ∧ sol.ratioCentralPotentialChartU hs κ 0=0 := by
  constructor <;> ext <;> simp [Solution.ratioCentralPotentialChartV,
    Solution.ratioCentralPotentialChartU,sol.ratioSquaredBranch_zero hs κ]

theorem Solution.ratioCentralPotentialCharts_source_even {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    (∀ᶠ z : ℝ×ℝ in 𝓝 0, ∀ r : Ioi (0:ℝ),
      (sol.complexPotentialDataV hs).squaredSource (sol.ratioCentralPotentialChartV hs κ (-z.1,z.2)) r=
        (sol.complexPotentialDataV hs).squaredSource (sol.ratioCentralPotentialChartV hs κ z) r) ∧
    (∀ᶠ z : ℝ×ℝ in 𝓝 0, ∀ r : Ioi (0:ℝ),
      (sol.complexPotentialDataU hs).squaredSource (sol.ratioCentralPotentialChartU hs κ (-z.1,z.2)) r=
        (sol.complexPotentialDataU hs).squaredSource (sol.ratioCentralPotentialChartU hs κ z) r) := by
  constructor <;> filter_upwards [sol.ratioSquaredBranch_even hs κ] with z hz <;> intro r
  · simp only [Solution.ratioCentralPotentialChartV,ComplexPotentialData.squaredSource,hz,neg_sq]
  · simp only [Solution.ratioCentralPotentialChartU,ComplexPotentialData.squaredSource,hz,neg_div,neg_sq]

def Solution.ratioCentralSourceV {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ t r : ℝ) : ℝ :=
  (sol.complexPotentialDataV hs).centralSource (sol.ratioCentralPotentialChartV hs κ) (t,0) r
def Solution.ratioCentralSourceU {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ t r : ℝ) : ℝ :=
  (sol.complexPotentialDataU hs).centralSource (sol.ratioCentralPotentialChartU hs κ) (t,0) r
def Solution.ratioCentralSourceCoefficientV {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ r : ℝ) : ℝ := (1/2:ℝ)*iteratedDeriv 2 (fun t => sol.ratioCentralSourceV hs κ t r) 0
def Solution.ratioCentralSourceCoefficientU {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ r : ℝ) : ℝ := (1/2:ℝ)*iteratedDeriv 2 (fun t => sol.ratioCentralSourceU hs κ t r) 0

theorem Solution.ratioCentralSources_L1_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 δ,
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r * |sol.ratioCentralSourceV hs κ (Real.sqrt ρ) r|)
        positiveRadiusMeasure ∧
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r * |sol.ratioCentralSourceU hs κ (Real.sqrt ρ) r|)
        positiveRadiusMeasure ∧
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r * |sol.ratioCentralSourceCoefficientV hs κ r|)
        positiveRadiusMeasure ∧
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r * |sol.ratioCentralSourceCoefficientU hs κ r|)
        positiveRadiusMeasure ∧
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |sol.ratioCentralSourceV hs κ (Real.sqrt ρ) r-sol.ratioCentralSourceV hs κ 0 r-
          ρ*sol.ratioCentralSourceCoefficientV hs κ r|) positiveRadiusMeasure ∧
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |sol.ratioCentralSourceU hs κ (Real.sqrt ρ) r-sol.ratioCentralSourceU hs κ 0 r-
          ρ*sol.ratioCentralSourceCoefficientU hs κ r|) positiveRadiusMeasure ∧
      (∫ r : Ioi (0:ℝ), radialSourceWeight r *
        |sol.ratioCentralSourceV hs κ (Real.sqrt ρ) r-sol.ratioCentralSourceV hs κ 0 r-
          ρ*sol.ratioCentralSourceCoefficientV hs κ r| ∂positiveRadiusMeasure)+
      (∫ r : Ioi (0:ℝ), radialSourceWeight r *
        |sol.ratioCentralSourceU hs κ (Real.sqrt ρ) r-sol.ratioCentralSourceU hs κ 0 r-
          ρ*sol.ratioCentralSourceCoefficientU hs κ r| ∂positiveRadiusMeasure) ≤ C*ρ^2 := by
  obtain ⟨K,η₀,C₀,hK,hη₀,hU,hV,hupperU,hupperV⟩ := sol.actual_squaredPotential_jet_envelope_data hs
  obtain ⟨bV,CV,hbV,hCV,hVb⟩ := (sol.complexPotentialDataV hs).centralSource_uniform_L1_remainder
    hK hV hη₀ hupperV (sol.ratioCentralPotentialCharts_contDiffAt hs κ 5).1
    (sol.ratioCentralPotentialCharts_zero hs κ).1 (sol.ratioCentralPotentialCharts_source_even hs κ).1
  obtain ⟨bU,CU,hbU,hCU,hUb⟩ := (sol.complexPotentialDataU hs).centralSource_uniform_L1_remainder
    hK hU hη₀ hupperU (sol.ratioCentralPotentialCharts_contDiffAt hs κ 5).2
    (sol.ratioCentralPotentialCharts_zero hs κ).2 (sol.ratioCentralPotentialCharts_source_even hs κ).2
  refine ⟨min (bV^2) (bU^2),CV+CU,lt_min (sq_pos_of_pos hbV) (sq_pos_of_pos hbU),add_pos hCV hCU,?_⟩
  intro ρ hρ
  have hv := hVb 0 (by simpa using hbV.le) ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  have hu := hUb 0 (by simpa using hbU.le) ρ ⟨hρ.1,hρ.2.trans (min_le_right _ _)⟩
  refine ⟨hv.1,hu.1,hv.2.2.1,hu.2.2.1,hv.2.2.2.1,hu.2.2.2.1,?_⟩
  calc
    _ ≤ CV*ρ^2+CU*ρ^2 := add_le_add hv.2.2.2.2 hu.2.2.2.2
    _ = (CV+CU)*ρ^2 := by ring

end RadialShooting

#print axioms RadialShooting.Solution.ratioCentralPotentialChartV
#print axioms RadialShooting.Solution.ratioCentralPotentialChartU
#print axioms RadialShooting.Solution.ratioCentralPotentialCharts_contDiffAt
#print axioms RadialShooting.Solution.ratioCentralPotentialCharts_zero
#print axioms RadialShooting.Solution.ratioCentralPotentialCharts_source_even
#print axioms RadialShooting.Solution.ratioCentralSourceV
#print axioms RadialShooting.Solution.ratioCentralSourceU
#print axioms RadialShooting.Solution.ratioCentralSourceCoefficientV
#print axioms RadialShooting.Solution.ratioCentralSourceCoefficientU
#print axioms RadialShooting.Solution.ratioCentralSources_L1_remainder
