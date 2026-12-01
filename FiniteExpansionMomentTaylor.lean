import FiniteExpansionBranchMoments
import FiniteExpansionCentralTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem squaredMass_even (d : ComplexPotentialData) (t : ℝ) (y : LogProfileSpace) :
    d.squaredMass (-t,y)=d.squaredMass (t,y) := by
  unfold squaredMass squaredObservable
  congr 1
  funext r
  simp only [squaredSource,neg_sq]

theorem squaredLogMoment_even (d : ComplexPotentialData) (t : ℝ) (y : LogProfileSpace) :
    d.squaredLogMoment (-t,y)=d.squaredLogMoment (t,y) := by
  unfold squaredLogMoment squaredObservable
  congr 1
  funext r
  simp only [squaredSource,neg_sq]

end RadialShooting.ComplexPotentialData

namespace RadialShooting

theorem Solution.squaredBranchMoments_even_both {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) : ∀ᶠ z in 𝓝 (0:SquaredBranchParameter),
    sol.squaredBranchMoments hs ((-z.1.1,-z.1.2),z.2)=sol.squaredBranchMoments hs z := by
  filter_upwards [sol.squaredBranch_even_both hs] with z hz
  simp only [Solution.squaredBranchMoments,hz,ComplexPotentialData.squaredMass_even,
    ComplexPotentialData.squaredLogMoment_even]

def Solution.ratioBranchMoments {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) (z : ℝ×ℝ) : (ℝ×ℝ)×(ℝ×ℝ) :=
  sol.squaredBranchMoments hs ((z.1,z.1/Real.sqrt κ),z.2)

theorem Solution.ratioBranchMoments_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (N : ℕ) (κ : ℝ) :
    ContDiffAt ℝ N (sol.ratioBranchMoments hs κ) 0 := by
  have hg : ContDiffAt ℝ N
      (fun z : ℝ×ℝ => ((z.1,z.1/Real.sqrt κ),z.2)) 0 :=
    (contDiffAt_fst.prodMk (contDiffAt_fst.div_const _)).prodMk contDiffAt_snd
  have hf : ContDiffAt ℝ N (sol.squaredBranchMoments hs) (((0:ℝ),0/Real.sqrt κ),0) := by
    have hz : (((0:ℝ),0/Real.sqrt κ),0)=(0:SquaredBranchParameter) := by ext <;> simp
    rw [hz]
    exact sol.squaredBranchMoments_contDiffAt hs N
  exact hf.comp (f := fun z : ℝ×ℝ => ((z.1,z.1/Real.sqrt κ),z.2)) 0 hg

theorem Solution.ratioBranchMoments_joint_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => sol.ratioBranchMoments hs z.1.2 (z.1.1,z.2))
      ((0,κ),0) := by
  have hf : ContDiffAt ℝ N (sol.squaredBranchMoments hs) (squaredRatioCoordinate ((0,κ),0)) := by
    rw [squaredRatioCoordinate_base]
    exact sol.squaredBranchMoments_contDiffAt hs N
  exact hf.comp _ (squaredRatioCoordinate_contDiffAt N hκ)

theorem Solution.ratioBranchMoments_even {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∀ᶠ z in 𝓝 (0:ℝ×ℝ), sol.ratioBranchMoments hs κ (-z.1,z.2)=
      sol.ratioBranchMoments hs κ z := by
  have hg : Continuous (fun z : ℝ×ℝ => ((z.1,z.1/Real.sqrt κ),z.2)) :=
    (continuous_fst.prodMk (continuous_fst.div_const _)).prodMk continuous_snd
  have ht : Tendsto (fun z : ℝ×ℝ => ((z.1,z.1/Real.sqrt κ),z.2)) (𝓝 0) (𝓝 0) := by
    convert! hg.tendsto 0 using 1
    simp only [Prod.fst_zero,Prod.snd_zero,zero_div]
    rfl
  filter_upwards [ht.eventually (sol.squaredBranchMoments_even_both hs)] with z hz
  simpa only [Solution.ratioBranchMoments,neg_div] using hz

def Solution.ratioMomentCoefficient {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) :=
  (1/2:ℝ) • iteratedDeriv 2 (fun t => sol.ratioBranchMoments hs κ (t,0)) 0

def Solution.ratioMomentCentralDerivative {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ t : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) :=
  deriv (fun τ => sol.ratioBranchMoments hs κ (t,τ)) 0

def Solution.ratioMomentCentralCoefficient {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) :=
  (1/2:ℝ) • iteratedDeriv 2 (sol.ratioMomentCentralDerivative hs κ) 0

/-- All four actual moment observables have a quadratic reciprocal-
parameter remainder, with their true derivative coefficients. -/
theorem Solution.ratioMoments_quadratic_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 δ,
      ‖sol.ratioBranchMoments hs κ (Real.sqrt ρ,0)-sol.ratioBranchMoments hs κ 0-
        ρ • sol.ratioMomentCoefficient hs κ‖ ≤ C*ρ^2 := by
  have hc : ContDiffAt ℝ 4 (fun t => sol.ratioBranchMoments hs κ (t,0)) 0 :=
    (sol.ratioBranchMoments_contDiffAt hs 4 κ).comp
      (f := fun t : ℝ => (t,(0:ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hz : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_id.prodMk continuousAt_const
  exact RadialPower.locally_even_sqrt_quadratic_remainder hc
    (hz.eventually (sol.ratioBranchMoments_even hs κ))

/-- The same genuine quadratic remainder for the actual central-data
derivative; this is not merely a derivative of a chosen Taylor polynomial. -/
theorem Solution.ratioMomentCentral_quadratic_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 δ,
      ‖sol.ratioMomentCentralDerivative hs κ (Real.sqrt ρ)-sol.ratioMomentCentralDerivative hs κ 0-
        ρ • sol.ratioMomentCentralCoefficient hs κ‖ ≤ C*ρ^2 := by
  have hc : ContDiffAt ℝ 4 (sol.ratioMomentCentralDerivative hs κ) 0 :=
    RadialPower.central_derivative_contDiffAt 4 (sol.ratioBranchMoments_contDiffAt hs 5 κ)
  have he : (fun t => sol.ratioMomentCentralDerivative hs κ (-t)) =ᶠ[𝓝 0]
      sol.ratioMomentCentralDerivative hs κ :=
    RadialPower.central_derivative_locally_even (sol.ratioBranchMoments_even hs κ)
  exact RadialPower.locally_even_sqrt_quadratic_remainder hc he

end RadialShooting

#print axioms RadialShooting.Solution.squaredBranchMoments_even_both
#print axioms RadialShooting.Solution.ratioBranchMoments_joint_contDiffAt
#print axioms RadialShooting.Solution.ratioMoments_quadratic_remainder
#print axioms RadialShooting.Solution.ratioMomentCentral_quadratic_remainder
