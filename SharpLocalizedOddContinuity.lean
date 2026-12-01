import LinearOddH2Reflection
import ProjectionLocalizedGraphH2
import SharpPlaneDirichletReflection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

noncomputable section

namespace RadialPower.SharpSchauder

open ProjectedLinear ProjectionBoundaryRegularity ProjectionBoundaryGeometry
open Set Filter Metric
open scoped Topology ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem continuous_zero_indicator
    {Ω : Set E} {P : E → ℝ}
    (hPC : ContinuousOn P (closure Ω))
    (hz : EqOn P (fun _ => 0) (frontier Ω)) :
    Continuous (Ω.indicator P) := by
  classical
  have heq : Ω.indicator P = Ω.piecewise P (fun _ => 0) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [heq]
  exact continuous_piecewise hz hPC continuousOn_const

theorem localized_graph_zero_extension_continuous
    {Ω : Set E} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ)
    {η P : E → ℝ}
    (hη : Continuous η)
    (hPC : ContinuousOn P (closure Ω))
    (hz : EqOn P (fun _ => 0) (frontier Ω)) :
    Continuous
      (fun x =>
        η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
          (P ∘ euclideanGraphLift χ) x) := by
  classical
  have hLift : Continuous (euclideanGraphLift χ) :=
    (euclideanGraphLift_contDiff hχ).continuous
  have heq :
      (fun x =>
        η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
          (P ∘ euclideanGraphLift χ) x) =
      (fun x => η x * Ω.indicator P (euclideanGraphLift χ x)) := by
    funext x
    by_cases hx : euclideanGraphLift χ x ∈ Ω
    · simp [hx]
    · simp [hx]
  rw [heq]
  exact hη.mul ((continuous_zero_indicator hPC hz).comp hLift)

theorem localized_graph_odd_continuous
    {Ω : Set E} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ)
    {η P : E → ℝ}
    (hη : Continuous η)
    (hPC : ContinuousOn P (closure Ω))
    (hz : EqOn P (fun _ => 0) (frontier Ω))
    (hdom : ∀ x ∈ tsupport η,
      x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP) :
    Continuous
      (oddExtension
        (fun x =>
          η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
            (P ∘ euclideanGraphLift χ) x)) := by
  classical
  let v : E → ℝ := fun x =>
    η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
      (P ∘ euclideanGraphLift χ) x
  have hv : Continuous v :=
    localized_graph_zero_extension_continuous hχ hη hPC hz
  have hi : (ProjectionBoundaryRegularity.UpperHalfPlane).indicator v = v := by
    funext x
    by_cases hx : x ∈ HP
    · exact indicator_of_mem hx v
    · have hvzero : v x = 0 := by
        by_cases hs : x ∈ tsupport η
        · have hout : x ∉ euclideanGraphLift χ ⁻¹' Ω :=
            fun hin => hx ((hdom x hs).mp hin)
          simp only [v, indicator_of_notMem hout, mul_zero]
        · have hηzero : η x = 0 := by
            by_contra hne
            apply hs
            change x ∈ closure (Function.support η)
            exact subset_closure (show x ∈ Function.support η from hne)
          simp only [v, hηzero, zero_mul]
      rw [indicator_of_notMem hx, hvzero]
  change Continuous (oddExtension v)
  rw [oddExtension_eq_zeroExtension_difference, hi]
  exact hv.sub (hv.comp normalReflection.continuous)

theorem oddExtension_tsupport_subset_closedBall
    {u : E → ℝ} {r : ℝ}
    (hs : tsupport u ⊆ closedBall (0 : E) r) :
    tsupport (oddExtension u) ⊆ closedBall (0 : E) r := by
  classical
  change closure (Function.support (oddExtension u)) ⊆
    closedBall (0 : E) r
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  change oddExtension u x ≠ 0 at hx
  by_contra hout
  have hreflect : normalReflection x ∉ closedBall (0 : E) r := by
    intro hr
    apply hout
    rw [mem_closedBall, dist_zero_right] at hr ⊢
    simpa only [normalReflection.norm_map] using hr
  have hzero : ∀ y : E, y ∉ closedBall (0 : E) r → u y = 0 := by
    intro y hy
    by_contra hne
    apply hy
    apply hs
    change y ∈ closure (Function.support u)
    exact subset_closure (show y ∈ Function.support u from hne)
  have hxzero : u x = 0 := hzero x hout
  have hrzero : u (normalReflection x) = 0 :=
    hzero (normalReflection x) hreflect
  apply hx
  simp only [oddExtension, hxzero, hrzero, neg_zero, ite_self]

theorem localized_graph_odd_tsupport_subset_closedBall
    {Ω : Set E} {χ : ℝ → ℝ} {η P : E → ℝ} {r : ℝ}
    (hs : tsupport η ⊆ closedBall (0 : E) r) :
    tsupport
      (oddExtension
        (fun x =>
          η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
            (P ∘ euclideanGraphLift χ) x)) ⊆
      closedBall (0 : E) r := by
  classical
  apply oddExtension_tsupport_subset_closedBall
  apply Set.Subset.trans _ hs
  change
    closure
      (Function.support
        (fun x =>
          η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
            (P ∘ euclideanGraphLift χ) x)) ⊆
    closure (Function.support η)
  apply closure_mono
  intro x hx
  change
    η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
      (P ∘ euclideanGraphLift χ) x ≠ 0 at hx
  change η x ≠ 0
  intro hzero
  apply hx
  simp only [hzero, zero_mul]

end RadialPower.SharpSchauder
