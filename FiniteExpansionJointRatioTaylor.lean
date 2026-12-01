import FiniteExpansionUniformCentralTaylor
import FiniteExpansionRightParameterBranch
import FiniteExpansionMomentTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def Solution.centeredRatioBranch {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) (z : (ℝ×ℝ)×ℝ) : ComplexProfilePair :=
  sol.ratioSquaredBranch hs (κ+z.1.2) (z.1.1,z.2)

def Solution.centeredRatioMoments {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) (z : (ℝ×ℝ)×ℝ) : (ℝ×ℝ)×(ℝ×ℝ) :=
  sol.ratioBranchMoments hs (κ+z.1.2) (z.1.1,z.2)

theorem Solution.centeredRatioBranch_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ContDiffAt ℝ N (sol.centeredRatioBranch hs κ) 0 := by
  let γ : (ℝ×ℝ)×ℝ → (ℝ×ℝ)×ℝ := fun z => ((z.1.1,κ+z.1.2),z.2)
  have hγ : ContDiffAt ℝ N γ 0 :=
    (contDiffAt_fst.fst.prodMk (contDiffAt_const.add contDiffAt_fst.snd)).prodMk contDiffAt_snd
  have hγ0 : γ 0=((0,κ),0) := by simp [γ]
  have hh := sol.ratioSquaredBranch_joint_contDiffAt hs N hκ
  rw [←hγ0] at hh
  exact hh.comp 0 hγ

theorem Solution.centeredRatioMoments_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ContDiffAt ℝ N (sol.centeredRatioMoments hs κ) 0 := by
  let γ : (ℝ×ℝ)×ℝ → (ℝ×ℝ)×ℝ := fun z => ((z.1.1,κ+z.1.2),z.2)
  have hγ : ContDiffAt ℝ N γ 0 :=
    (contDiffAt_fst.fst.prodMk (contDiffAt_const.add contDiffAt_fst.snd)).prodMk contDiffAt_snd
  have hγ0 : γ 0=((0,κ),0) := by simp [γ]
  have hh := sol.ratioBranchMoments_joint_contDiffAt hs N hκ
  rw [←hγ0] at hh
  exact hh.comp 0 hγ

theorem Solution.centeredRatioBranch_even {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    (fun z : (ℝ×ℝ)×ℝ => sol.centeredRatioBranch hs κ ((-z.1.1,z.1.2),z.2)) =ᶠ[𝓝 0]
      sol.centeredRatioBranch hs κ := by
  let γ : (ℝ×ℝ)×ℝ → ℝ×(ℝ×ℝ) := fun z => (z.1.1,(κ+z.1.2,z.2))
  have hγ : ContinuousAt γ 0 :=
    continuousAt_fst.fst.prodMk ((continuousAt_const.add continuousAt_fst.snd).prodMk continuousAt_snd)
  have ht : Tendsto γ (𝓝 0) (𝓝 (0,(κ,0))) := by simpa [γ] using hγ.tendsto
  exact (sol.signedRatioParameterBranch_even hs hκ).comp_tendsto ht

theorem Solution.centeredRatioMoments_even {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    (fun z : (ℝ×ℝ)×ℝ => sol.centeredRatioMoments hs κ ((-z.1.1,z.1.2),z.2)) =ᶠ[𝓝 0]
      sol.centeredRatioMoments hs κ := by
  let γ : (ℝ×ℝ)×ℝ → SquaredBranchParameter :=
    fun z => ((z.1.1,z.1.1/Real.sqrt (κ+z.1.2)),z.2)
  have hc : ContinuousAt γ 0 := by
    let ψ : (ℝ×ℝ)×ℝ → (ℝ×ℝ)×ℝ := fun z => ((z.1.1,κ+z.1.2),z.2)
    have hψ : ContDiffAt ℝ 0 ψ 0 :=
      (contDiffAt_fst.fst.prodMk (contDiffAt_const.add contDiffAt_fst.snd)).prodMk contDiffAt_snd
    have hψ0 : ψ 0=((0,κ),0) := by simp [ψ]
    have hh := squaredRatioCoordinate_contDiffAt 0 hκ
    rw [←hψ0] at hh
    exact (hh.comp 0 hψ).continuousAt
  have hγ0 : γ 0=0 := by ext <;> simp [γ]
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := by simpa only [hγ0] using hc.tendsto
  filter_upwards [ht.eventually (sol.squaredBranchMoments_even_both hs)] with z hz
  simpa only [Solution.centeredRatioMoments,Solution.ratioBranchMoments,γ,neg_div] using hz

theorem Solution.centeredRatioBranch_uniform_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : ℝ×ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Icc 0 (b^2),
      ‖sol.centeredRatioBranch hs κ ((Real.sqrt ρ,p.1),p.2)-
        sol.centeredRatioBranch hs κ ((0,p.1),p.2)-
        ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t => sol.centeredRatioBranch hs κ ((t,p.1),p.2)) 0)‖ ≤ C*ρ^2 :=
  RadialPower.locally_even_sqrt_uniform_value_remainder
    (sol.centeredRatioBranch_contDiffAt hs hκ 4) (sol.centeredRatioBranch_even hs hκ)

theorem Solution.centeredRatioBranch_uniform_central_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : ℝ×ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Icc 0 (b^2),
      ‖RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((Real.sqrt ρ,p.1),p.2)-
        RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((0,p.1),p.2)-
        ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t =>
          RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) ((t,p.1),p.2)) 0)‖ ≤ C*ρ^2 :=
  RadialPower.locally_even_sqrt_uniform_central_remainder
    (sol.centeredRatioBranch_contDiffAt hs hκ 5) (sol.centeredRatioBranch_even hs hκ)

theorem Solution.centeredRatioMoments_uniform_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : ℝ×ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Icc 0 (b^2),
      ‖sol.centeredRatioMoments hs κ ((Real.sqrt ρ,p.1),p.2)-
        sol.centeredRatioMoments hs κ ((0,p.1),p.2)-
        ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t => sol.centeredRatioMoments hs κ ((t,p.1),p.2)) 0)‖ ≤ C*ρ^2 :=
  RadialPower.locally_even_sqrt_uniform_value_remainder
    (sol.centeredRatioMoments_contDiffAt hs hκ 4) (sol.centeredRatioMoments_even hs hκ)

theorem Solution.centeredRatioMoments_uniform_central_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : ℝ×ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Icc 0 (b^2),
      ‖RadialPower.lastParameterPartial (sol.centeredRatioMoments hs κ) ((Real.sqrt ρ,p.1),p.2)-
        RadialPower.lastParameterPartial (sol.centeredRatioMoments hs κ) ((0,p.1),p.2)-
        ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t =>
          RadialPower.lastParameterPartial (sol.centeredRatioMoments hs κ) ((t,p.1),p.2)) 0)‖ ≤ C*ρ^2 :=
  RadialPower.locally_even_sqrt_uniform_central_remainder
    (sol.centeredRatioMoments_contDiffAt hs hκ 5) (sol.centeredRatioMoments_even hs hκ)

end RadialShooting

#print axioms RadialShooting.Solution.centeredRatioBranch_uniform_remainder
#print axioms RadialShooting.Solution.centeredRatioBranch_uniform_central_remainder
#print axioms RadialShooting.Solution.centeredRatioMoments_uniform_remainder
#print axioms RadialShooting.Solution.centeredRatioMoments_uniform_central_remainder
