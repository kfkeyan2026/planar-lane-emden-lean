import PaperClosureGreenKernel
import PaperGreenCutoffSplit
import PaperGreenResidualGradient
import PaperClosureGradientDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

theorem green_continuousOn_closed_field (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {a : E} (ha : a ∈ D.region) {S : Set E} (hS : S ⊆ closure D.region)
    (hSa : ∀ x ∈ S, x ≠ a) : ContinuousOn (fun x => Perron.green D hg x a) S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let X : S → closure D.region := fun x => ⟨x,hS x.property⟩
  have hX : Continuous X := continuous_subtype_val.subtype_mk _
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : ContinuousAt (fun y : S => (X y,a)) x := (hX.prodMk continuous_const).continuousAt
  exact ContinuousAt.comp (f := fun y : S => (X y,a))
    (green_closure_continuousAt D hg (X x) ha (hSa x x.property)) hc

theorem finite_green_continuousOn_closed_field (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {ι : Type*} (F : Finset ι) (a : ι → E) (c : ι → ℝ)
    (hFD : ∀ i ∈ F, a i ∈ D.region) {S : Set E} (hS : S ⊆ closure D.region)
    (hSF : ∀ x ∈ S, ∀ i ∈ F, x ≠ a i) :
    ContinuousOn (fun x => ∑ i ∈ F, c i*Perron.green D hg x (a i)) S := by
  apply continuousOn_finsetSum
  intro i hi
  exact continuousOn_const.mul (green_continuousOn_closed_field D hg (hFD i hi) hS
    (fun x hx => hSF x hx i hi))

theorem finite_green_zero_boundary (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {ι : Type*} (F : Finset ι) (a : ι → E) (c : ι → ℝ)
    (hFD : ∀ i ∈ F, a i ∈ D.region) {x : E} (hx : x ∈ frontier D.region) :
    (∑ i ∈ F, c i*Perron.green D hg x (a i))=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [GreenOperator.perron_green_boundary D hg hx (hFD i hi),mul_zero]

/-- The actual Green residual is continuous on the closed punctured domain and
has its original zero Dirichlet trace. No boundary derivative is assumed. -/
theorem solution_green_residual_closed_regular (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {ι : Type*} (F : Finset ι) (a : ι → E) (c : ι → ℝ)
    (hFD : ∀ i ∈ F, a i ∈ D.region)
    {p q : ℝ} (Z : Solution D p q) (s : ℝ) :
    ContinuousOn (fun x => s*Z.u x-∑ i ∈ F, c i*Perron.green D hg x (a i))
      (closure D.region \ (a '' (F : Set ι))) ∧
    ∀ x ∈ frontier D.region, s*Z.u x-∑ i ∈ F, c i*Perron.green D hg x (a i)=0 := by
  constructor
  · apply (continuousOn_const.mul (Z.continuous_u.mono (fun _ hx => hx.1))).sub
    exact finite_green_continuousOn_closed_field D hg F a c hFD (fun _ hx => hx.1)
      (fun x hx i hi he => hx.2 ⟨i,hi,he.symm⟩)
  · intro x hx
    rw [Z.boundary_u x hx,finite_green_zero_boundary D hg F a c hFD hx,mul_zero,sub_self]

/-- The actual PDE, canonical Green field, original trace and boundary estimates
give derivative decay uniformly at all interior points of closed-domain compact
sets avoiding the finite poles. -/
theorem solution_green_residual_closure_gradient (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {ι : Type*} (F : Finset ι) (a : ι → E) (c : ι → ℝ)
    (hFD : ∀ i ∈ F, a i ∈ D.region)
    (p q s : ℕ → ℝ) (Z : ∀ n, Solution D (p n) (q n))
    (hv : ∀ T : Set E, IsCompact T → T ⊆ closure D.region →
      (∀ i ∈ F, a i ∉ T) → ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ T,
        |s n*(Z n).u x-∑ i ∈ F, c i*Perron.green D hg x (a i)| < ε)
    (hs : ∀ T : Set E, IsCompact T → T ⊆ closure D.region →
      (∀ i ∈ F, a i ∉ T) → ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D.region ∩ T,
        |s n*((Z n).v x)^(p n)| < ε)
    {S : Set E} (hSc : IsCompact S) (hS : S ⊆ closure D.region)
    (hSF : ∀ i ∈ F, a i ∉ S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D.region ∩ S,
      ‖fderiv ℝ (fun z => s n*(Z n).u z-∑ i ∈ F, c i*Perron.green D hg z (a i)) x‖ < ε := by
  let O : Set E := (a '' (F : Set ι))ᶜ
  have hO : IsOpen O := (F.finite_toSet.image a).isClosed.isOpen_compl
  have hsub : S ⊆ closure D.region ∩ O := by
    intro x hx
    refine ⟨hS hx,?_⟩
    rintro ⟨i,hi,he⟩
    exact hSF i hi (he ▸ hx)
  have hclosed (n : ℕ) := solution_green_residual_closed_regular D hg F a c hFD (Z n) (s n)
  have hreg (n : ℕ) (x : E) (hx : x ∈ D.region ∩ O) :=
    solution_green_residual_regular D hg F a c (Z n) (s n) hx.1
      (fun i hi => ⟨hFD i hi,fun he => hx.2 ⟨i,hi,he.symm⟩⟩)
  apply compact_closure_gradient_decay D.isOpen hO (fun x hx => hg x hx.1)
    (fun n z => s n*(Z n).u z-∑ i ∈ F, c i*Perron.green D hg z (a i))
    (fun n => (hclosed n).1) (fun n x hx => (hreg n x hx).1)
    (fun n x hx => (hclosed n).2 x hx.1) ?_ ?_ hSc hsub
  · intro T hTc hT
    exact hv T hTc (fun _ hx => (hT hx).1)
      (fun i hi hx => (hT hx).2 ⟨i,hi,rfl⟩)
  · intro T hTc hT ε hε
    have hh := hs T hTc (fun _ hx => (hT hx).1)
      (fun i hi hx => (hT hx).2 ⟨i,hi,rfl⟩) ε hε
    filter_upwards [hh] with n hn x hx
    rw [(hreg n x ⟨hx.1,(hT hx.2).2⟩).2,abs_neg]
    exact hn x hx

end PlanarArxiv.Concentration
