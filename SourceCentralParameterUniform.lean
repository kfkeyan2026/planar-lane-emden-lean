import SourceCentralParameterSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

def CentralL1QuadraticBound (d : ComplexPotentialData)
    (Γ : ℝ×ℝ → SquaredProfileParameter) (C τ ρ : ℝ) : Prop :=
  Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
    |d.centralSource Γ (Real.sqrt ρ,τ) r|) positiveRadiusMeasure ∧
  Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
    |d.centralSource Γ (0,τ) r|) positiveRadiusMeasure ∧
  Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
    |d.centralSourceCoefficient Γ τ r|) positiveRadiusMeasure ∧
  Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
    |d.centralSource Γ (Real.sqrt ρ,τ) r-d.centralSource Γ (0,τ) r-
      ρ*d.centralSourceCoefficient Γ τ r|) positiveRadiusMeasure ∧
  (∫ r : Ioi (0:ℝ), radialSourceWeight r *
    |d.centralSource Γ (Real.sqrt ρ,τ) r-d.centralSource Γ (0,τ) r-
      ρ*d.centralSourceCoefficient Γ τ r| ∂positiveRadiusMeasure) ≤ C*ρ^2

theorem CentralL1QuadraticBound.mono {d : ComplexPotentialData}
    {Γ : ℝ×ℝ → SquaredProfileParameter} {C D τ ρ : ℝ}
    (h : d.CentralL1QuadraticBound Γ C τ ρ) (hCD : C ≤ D) :
    d.CentralL1QuadraticBound Γ D τ ρ :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    h.2.2.2.2.trans (mul_le_mul_of_nonneg_right hCD (sq_nonneg ρ))⟩

/-- Genuine central derivatives and their quadratic remainder admit constants
uniform in both the middle Banach parameter and the central parameter. -/
theorem centralSource_parameter_uniform_L1_remainder (d : ComplexPotentialData)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀) (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {Γ : (ℝ×P)×ℝ → SquaredProfileParameter}
    (hΓ : ContDiffAt ℝ 5 Γ 0) (hzero : Γ 0=0)
    (he : ∀ᶠ z : (ℝ×P)×ℝ in 𝓝 0, ∀ r : Ioi (0:ℝ),
      d.squaredSource (Γ ((-z.1.1,z.1.2),z.2)) r=d.squaredSource (Γ z) r) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : P, ‖p‖ ≤ b →
      ∀ τ : ℝ, |τ| ≤ b → ∀ ρ ∈ Icc 0 (b^2),
        d.CentralL1QuadraticBound (RadialPower.middleParameterSlice Γ p) C τ ρ := by
  obtain ⟨b₀,hb₀,G,hGi,hG0,hjets⟩ :=
    d.squaredSource_joint_fifth_envelope hK hbase hη₀ hupper hΓ hzero
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp he
  let b := min b₀ (a/2)
  have hb : 0 < b := lt_min hb₀ (half_pos ha)
  have hbb : b ≤ b₀ := min_le_left _ _
  have hba : b < a := (min_le_right _ _).trans_lt (by linarith)
  have hI : 0 ≤ ∫ r, G r ∂positiveRadiusMeasure := integral_nonneg hG0
  refine ⟨b,(∫ r, G r ∂positiveRadiusMeasure)+1,hb,by linarith,?_⟩
  intro p hp
  have hz {z : ℝ×ℝ} (hzb : ‖z‖ ≤ b) : ‖((z.1,p),z.2)‖ ≤ b := by
    have ht := (norm_fst_le z).trans hzb
    have hτ := (norm_snd_le z).trans hzb
    simpa only [Prod.norm_def] using max_le (max_le ht hp) hτ
  have hsmooth : ∀ z : ℝ×ℝ, ‖z‖ ≤ b → ∀ r : Ioi (0:ℝ),
      ContDiffAt ℝ 5 (fun x => d.squaredSource (RadialPower.middleParameterSlice Γ p x) r) z ∧
      ∀ n ≤ 5, ‖iteratedFDeriv ℝ n
        (fun x => d.squaredSource (RadialPower.middleParameterSlice Γ p x) r*radialSourceWeight r) z‖ ≤ G r := by
    intro z hzb r
    have hh := hjets ((z.1,p),z.2) ((hz hzb).trans hbb) r
    refine ⟨RadialPower.middleParameterSlice_contDiffAt hh.1,?_⟩
    intro n hn
    exact (RadialPower.norm_iteratedFDeriv_middleParameterSlice_le n p z
      ((hh.1.mul contDiffAt_const).of_le (by exact_mod_cast hn))).trans (hh.2 n hn)
  have hsliceEven : ∀ τ : ℝ, |τ| ≤ b → ∀ r : Ioi (0:ℝ),
      (fun z : ℝ×ℝ => d.squaredSource (RadialPower.middleParameterSlice Γ p (-z.1,z.2)) r)
        =ᶠ[𝓝 (0,τ)] (fun z => d.squaredSource (RadialPower.middleParameterSlice Γ p z) r) := by
    intro τ hτ r
    have hcenter : ((0,p),τ) ∈ Metric.ball (0:(ℝ×P)×ℝ) a := by
      rw [Metric.mem_ball,dist_zero_right]
      have hzt : ‖((0:ℝ),τ)‖ ≤ b := by
        simpa only [Prod.norm_def,Real.norm_eq_abs,abs_zero,max_eq_right (abs_nonneg τ)] using hτ
      exact (hz hzt).trans_lt hba
    have ht : Tendsto (fun z : ℝ×ℝ => ((z.1,p),z.2)) (𝓝 (0,τ)) (𝓝 ((0,p),τ)) :=
      (continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_snd
    filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hcenter)] with z hza
    exact hball hza r
  exact d.centralSource_L1_remainder_of_jets hb hG0 hsmooth hsliceEven hGi

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.CentralL1QuadraticBound
#print axioms RadialShooting.ComplexPotentialData.CentralL1QuadraticBound.mono
#print axioms RadialShooting.ComplexPotentialData.centralSource_parameter_uniform_L1_remainder
