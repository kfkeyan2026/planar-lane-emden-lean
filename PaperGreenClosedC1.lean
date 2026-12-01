import PaperC2GradientApproximation
import PaperC2ClosedRegularity
import PaperGreenPairClosureGradient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- Genuine original solutions construct the closed C1 finite Green field
and its boundary residual derivatives from the already-proved value and
interior gradient convergence. No closed C1 for the Green field is assumed. -/
theorem solution_green_closed_C1 (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {ι : Type*} (F : Finset ι) (a : ι → E) (c : ι → ℝ)
    (hFD : ∀ i ∈ F, a i ∈ D.region)
    (p q s : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (Z : ∀ n, Solution D (p n) (q n))
    (hv : ∀ T : Set E, IsCompact T → T ⊆ closure D.region →
      (∀ i ∈ F, a i ∉ T) → ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T,
      |s n*(Z n).u x-∑ i ∈ F, c i*Perron.green D hg x (a i)| < ε)
    (hd : ∀ T : Set E, IsCompact T → T ⊆ closure D.region →
      (∀ i ∈ F, a i ∉ T) → ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D.region ∩ T,
      ‖fderiv ℝ (fun z => s n*(Z n).u z-∑ i ∈ F, c i*Perron.green D hg z (a i)) x‖ < ε) :
    ContDiffOn ℝ 1 (fun z => ∑ i ∈ F, c i*Perron.green D hg z (a i))
      (closure D.region \ a '' (F : Set ι)) ∧
      ∀ S : Set E, IsCompact S → S ⊆ closure D.region → (∀ i ∈ F, a i ∉ S) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
          ‖fderivWithin ℝ (fun z => s n*(Z n).u z-∑ i ∈ F, c i*Perron.green D hg z (a i))
            (closure D.region \ a '' (F : Set ι)) x‖ < ε := by
  let O : Set E := (a '' (F : Set ι))ᶜ
  have hO : IsOpen O := (F.finite_toSet.image a).isClosed.isOpen_compl
  have hfn (n : ℕ) : ContDiffOn ℝ 1 (fun z => s n*(Z n).u z) (closure D.region ∩ O) :=
    (contDiffOn_const.mul (BoundaryRegularity.solution_closed_C1 D hg (hp n) (hq n) (Z n)).1).mono
      inter_subset_left
  have hgd (x : E) (hx : x ∈ D.region ∩ O) :
      DifferentiableAt ℝ (fun z => ∑ i ∈ F, c i*Perron.green D hg z (a i)) x :=
    (Perron.finite_green_harmonic_field D hg F a c hx.1
      (fun i hi => ⟨hFD i hi,fun he => hx.2 ⟨i,hi,he.symm⟩⟩)).1.differentiableAt (by norm_num)
  have hfg (x : E) (hx : x ∈ closure D.region ∩ O) :
      Tendsto (fun n => s n*(Z n).u x) atTop
        (𝓝 (∑ i ∈ F, c i*Perron.green D hg x (a i))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hv {x} isCompact_singleton (singleton_subset_iff.mpr hx.1)
      (by intro i hi he; exact hx.2 ⟨i,hi,mem_singleton_iff.mp he⟩) ε hε] with n hn
    simpa only [Real.dist_eq] using hn x (mem_singleton x)
  have hda : ∀ T : Set E, IsCompact T → T ⊆ closure D.region ∩ O →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D.region ∩ T,
      ‖fderiv ℝ (fun z => s n*(Z n).u z-∑ i ∈ F, c i*Perron.green D hg z (a i)) x‖ < ε := by
    intro T hTc hT
    exact hd T hTc (fun _ hx => (hT hx).1)
      (fun i hi hx => (hT hx).2 ⟨i,hi,rfl⟩)
  obtain ⟨hc,hder⟩ := C2_closed_C1_of_interior_gradient_approximation D.isOpen hO hg
    (fun n z => s n*(Z n).u z) (fun z => ∑ i ∈ F, c i*Perron.green D hg z (a i))
    hfn hgd hfg hda
  refine ⟨hc,fun S hSc hS hSF => hder S hSc ?_⟩
  intro x hx
  refine ⟨hS hx,?_⟩
  rintro ⟨i,hi,he⟩
  exact hSF i hi (he ▸ hx)

end PlanarArxiv.Concentration
