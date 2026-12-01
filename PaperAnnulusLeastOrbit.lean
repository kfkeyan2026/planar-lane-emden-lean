import PaperAnnulusPhysicalKernel
import PaperAnnulusShellClassification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration
open PlanarArxiv.BranchSeparation PlanarArxiv.GroundStateBranches
variable {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

/-- All members of the physical low-energy class form exactly one rotation
orbit, including the least-energy equivalence and its full Dirichlet kernel,
once actual one-core sequences have been identified on this fixed shell. -/
theorem ShellBranch.low_energy_classification (S:ShellBranch hr hrb hg k₀ k₁)
    (hk₀:0<k₀) {η:ℝ} (hη:0<η) (hη₁:η<1) (hid:S.Identifies):
    let D:=annulusDomain r b hr hrb
    ∃T:ℝ,S.threshold ≤ T ∧ ∀p≥T,∀κ:Icc k₀ k₁,
      ∃Z₀:Solution D p ((κ:ℝ)*p),IsLeastEnergy Z₀ ∧
        ∀Z:Solution D p ((κ:ℝ)*p),
          (solutionEnergy Z ≤ (2-η)*minimumEnergy D p ((κ:ℝ)*p) ↔
            ∃θ:ℝ,sameFields Z (AnnulusNonuniqueness.rotated (annulus_rotation r b) Z₀ θ)) ∧
          (solutionEnergy Z ≤ (2-η)*minimumEnergy D p ((κ:ℝ)*p) ↔ IsLeastEnergy Z) ∧
          (solutionEnergy Z ≤ (2-η)*minimumEnergy D p ((κ:ℝ)*p) → RotationKernel Z):=by
  intro D
  obtain ⟨Q,hQ,hcover⟩:=S.uniform_low_energy_members hk₀ hη hid
  let T:=max Q (max 2 (2/k₀))
  have ht:Q ≤ T:=le_max_left _ _
  refine ⟨T,hQ.trans ht,?_⟩
  intro p hp κ
  have hps:=hQ.trans (ht.trans hp)
  have hp₂:2 ≤ p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpκ:2/k₀ ≤ p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hq₂:2 ≤ (κ:ℝ)*p:=((div_le_iff₀ hk₀).mp hpκ).trans (by rw [mul_comm p];exact mul_le_mul_of_nonneg_right κ.property.1 (by linarith))
  obtain ⟨Z₀,_hz₀,horbit⟩:=S.orbit_iff hps κ
  obtain ⟨W,hW,_⟩:=GreenOperator.least_energy_attained D hg hp₂ hq₂ (annulus_preconnected hr)
  let M:=minimumEnergy D p ((κ:ℝ)*p)
  have hM:0<M:=minimumEnergy_pos D hg (annulus_preconnected hr) hp₂ hq₂
  have hcut:M ≤ (2-η)*M:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hη₁.le) hM.le]
  have hWM:M=solutionEnergy W:=minimumEnergy_eq_of_isLeastEnergy D hg (annulus_preconnected hr) hp₂ hq₂ W hW
  have energy_of_member (Z:Solution D p ((κ:ℝ)*p)) (hm:S.Member hps κ Z):solutionEnergy Z=solutionEnergy Z₀:=by
    obtain ⟨θ,he⟩:=(horbit Z).mp hm
    exact (sameFields_energy he).trans (pullback_energy (planeRotation θ) (annulus_rotation r b θ)
      (annulus_C4_graph hr hrb) (by linarith) (by linarith) Z₀)
  have hwmem:=hcover p hps (ht.trans hp) κ W (hWM ▸ hcut)
  have h₀:solutionEnergy Z₀=M:=(energy_of_member W hwmem).symm.trans hWM.symm
  have least (Z:Solution D p ((κ:ℝ)*p)) (he:solutionEnergy Z=M):IsLeastEnergy Z:=
    fun V=>he ▸ minimumEnergy_le_solution D hg (annulus_preconnected hr) hp₂ hq₂ V
  refine ⟨Z₀,least Z₀ h₀,?_⟩
  intro Z
  have hiff:solutionEnergy Z ≤ (2-η)*M ↔ S.Member hps κ Z:=⟨hcover p hps (ht.trans hp) κ Z,
    fun hm=>((energy_of_member Z hm).trans h₀).le.trans hcut⟩
  refine ⟨hiff.trans (horbit Z),⟨fun hz=>least Z ((energy_of_member Z (hiff.mp hz)).trans h₀),?_⟩,?_⟩
  · intro hz
    exact (minimumEnergy_eq_of_isLeastEnergy D hg (annulus_preconnected hr) hp₂ hq₂ Z hz).symm.le.trans hcut
  · intro hz
    obtain ⟨ξ,hξ,hzero,hz'⟩:=hiff.mp hz
    exact S.rotation_kernel hξ hzero hz'

end PlanarArxiv.AnnularGreen
