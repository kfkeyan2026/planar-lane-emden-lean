import PaperMatching
import PaperInteriorGradientDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric InnerProductSpace PlanarPDE
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open scoped Topology
namespace PlanarArxiv.Perron
local notation "E" => PlanarPDE.Plane

theorem green_harmonic_field (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x a : E} (hx : x ∈ D.region) (ha : a ∈ D.region) (hne : x ≠ a) :
    ContDiffAt ℝ 2 (fun z => green D hg z a) x ∧
      Laplacian.laplacian (fun z => green D hg z a) x=0 := by
  let J := complexPlaneIsometry
  have hm {y : E} (hy : y ∈ D.region) : J.symm y ∈ (domain D hg).region := by
    change J (J.symm y) ∈ D.region
    simpa only [J.apply_symm_apply] using hy
  have h := PDELibNextR25.PlanarGreenRobin.harmonic_kernel (hm ha) (hm hx)
    (fun he => hne (J.symm.injective he))
  refine ⟨h.1.comp x J.symm.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
  exact (J.symm.laplacian_comp _ x).trans h.2.self_of_nhds

theorem finite_green_harmonic_field {ι : Type*} (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c : ι → ℝ) {x : E} (hx : x ∈ D.region)
    (hF : ∀ i ∈ F, a i ∈ D.region ∧ x ≠ a i) :
    ContDiffAt ℝ 2 (fun z => ∑ i ∈ F, c i*green D hg z (a i)) x ∧
      Laplacian.laplacian (fun z => ∑ i ∈ F, c i*green D hg z (a i)) x=0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨contDiffAt_const,by simp⟩
  | @insert i F ha ih =>
    obtain ⟨hca,hΔa⟩ := green_harmonic_field D hg hx (hF i (Finset.mem_insert_self i F)).1
      (hF i (Finset.mem_insert_self i F)).2
    obtain ⟨hcF,hΔF⟩ := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    have hcm : ContDiffAt ℝ 2 (fun z => c i*green D hg z (a i)) x := contDiffAt_const.mul hca
    have hΔm : Laplacian.laplacian (fun z => c i*green D hg z (a i)) x=0 := by
      change Laplacian.laplacian (c i • fun z => green D hg z (a i)) x=0
      rw [laplacian_smul (c i) hca,hΔa,smul_zero]
    simp only [Finset.sum_insert ha]
    refine ⟨hcm.add hcF,?_⟩
    exact (hcm.laplacian_add hcF).trans (by rw [hΔm,hΔF]; exact zero_add 0)

end PlanarArxiv.Perron
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- Compact-local convergence of values and actual Laplacians yields compact-local
convergence of the actual derivatives, using a larger compact neighborhood. -/
theorem compact_gradient_decay {Ω : Set E} (hΩ : IsOpen Ω)
    (u : ℕ → E → ℝ) (hu : ∀ n, ContDiffOn ℝ 2 (u n) Ω)
    (hv : ∀ T : Set E, IsCompact T → T ⊆ Ω →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T, |u n x| < ε)
    (hΔ : ∀ T : Set E, IsCompact T → T ⊆ Ω →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T, |Laplacian.laplacian (u n) x| < ε)
    {S : Set E} (hSc : IsCompact S) (hS : S ⊆ Ω) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, ‖fderiv ℝ (u n) x‖ < ε := by
  obtain ⟨δ,hδ,hT⟩ := hSc.exists_cthickening_subset_open hΩ hS
  have hTc : IsCompact (cthickening δ S) := hSc.cthickening
  apply uniform_interior_gradient_decay (r := δ/2) (half_pos hδ)
    (Ω := cthickening δ S)
  · intro x hx
    rw [show 2*(δ/2)=δ by ring]
    exact (ball_subset_thickening hx δ).trans (thickening_subset_cthickening δ S)
  · exact fun n => (hu n).mono hT
  · exact hv _ hTc hT
  · exact hΔ _ hTc hT

end PlanarArxiv.Concentration
