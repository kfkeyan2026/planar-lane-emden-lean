import PaperInteriorGreenHarmonic
import PaperGreenPairValues

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

theorem solution_green_residual_regular (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {ι : Type*} (F : Finset ι) (a : ι → E) (c : ι → ℝ)
    {p q : ℝ} (Z : Solution D p q) (s : ℝ)
    {x : E} (hx : x ∈ D.region) (hF : ∀ i ∈ F, a i ∈ D.region ∧ x ≠ a i) :
    ContDiffAt ℝ 2 (fun z => s*Z.u z-∑ i ∈ F, c i*Perron.green D hg z (a i)) x ∧
    Laplacian.laplacian (fun z => s*Z.u z-∑ i ∈ F, c i*Perron.green D hg z (a i)) x
      = -(s*(Z.v x)^p) := by
  obtain ⟨hG,hΔG⟩ := Perron.finite_green_harmonic_field D hg F a c hx hF
  have hu : ContDiffAt ℝ 2 (fun z => s*Z.u z) x := contDiffAt_const.mul (Z.smooth_u x hx)
  refine ⟨hu.sub hG,?_⟩
  change Laplacian.laplacian ((fun z => s*Z.u z)-(fun z => ∑ i ∈ F, c i*Perron.green D hg z (a i))) x= _
  rw [hu.laplacian_sub hG,hΔG,sub_zero]
  change Laplacian.laplacian (s • Z.u) x= - (s*Z.v x^p)
  rw [laplacian_smul s (Z.smooth_u x hx)]
  have he := Z.equation_u x hx
  change s*Laplacian.laplacian Z.u x= _
  rw [←he]
  ring

/-- Value and source convergence on all interior compact sets off the finite
centres imply convergence of derivatives of the actual Green residual. -/
theorem solution_green_residual_interior_gradient (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {ι : Type*} (F : Finset ι) (a : ι → E) (c : ι → ℝ)
    (hFD : ∀ i ∈ F, a i ∈ D.region)
    (p q s : ℕ → ℝ) (Z : ∀ n, Solution D (p n) (q n))
    (hv : ∀ T : Set E, IsCompact T → T ⊆ D.region →
      (∀ i ∈ F, a i ∉ T) → ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T,
      |s n*(Z n).u x-∑ i ∈ F, c i*Perron.green D hg x (a i)| < ε)
    (hs : ∀ T : Set E, IsCompact T → T ⊆ D.region →
      (∀ i ∈ F, a i ∉ T) → ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T,
      |s n*((Z n).v x)^(p n)| < ε)
    {S : Set E} (hSc : IsCompact S) (hS : S ⊆ D.region) (hSF : ∀ i ∈ F, a i ∉ S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      ‖fderiv ℝ (fun z => s n*(Z n).u z-∑ i ∈ F, c i*Perron.green D hg z (a i)) x‖ < ε := by
  let B : Set E := a '' (F : Set ι)
  let O : Set E := D.region \ B
  have hO : IsOpen O := D.isOpen.sdiff (F.finite_toSet.image a).isClosed
  have hsub : S ⊆ O := by
    intro x hx
    refine ⟨hS hx,?_⟩
    rintro ⟨i,hi,he⟩
    exact hSF i hi (he ▸ hx)
  have hreg (n : ℕ) (x : E) (hx : x ∈ O) := solution_green_residual_regular D hg F a c (Z n) (s n)
    hx.1 (by
      intro i hi
      exact ⟨hFD i hi,fun he => hx.2 ⟨i,hi,he.symm⟩⟩)
  apply compact_gradient_decay hO
    (fun n z => s n*(Z n).u z-∑ i ∈ F, c i*Perron.green D hg z (a i))
    (fun n x hx => (hreg n x hx).1.contDiffWithinAt) ?_ ?_ hSc hsub
  · intro T hTc hT
    exact hv T hTc (fun _ hx => (hT hx).1)
      (fun i hi hx => (hT hx).2 ⟨i,hi,rfl⟩)
  · intro T hTc hT ε hε
    have hh := hs T hTc (fun _ hx => (hT hx).1)
      (fun i hi hx => (hT hx).2 ⟨i,hi,rfl⟩) ε hε
    filter_upwards [hh] with n hn x hx
    rw [(hreg n x (hT hx)).2,abs_neg]
    exact hn x hx

end PlanarArxiv.Concentration
