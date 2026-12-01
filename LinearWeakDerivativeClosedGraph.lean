import LinearHigherCoverNorm
import Mathlib.Analysis.Normed.Operator.Banach

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine distributional derivatives are closed under convergence of
their actual Lp classes. -/
theorem weakPartial_Lp_limit {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {i : Fin 2}
    {u g : ℕ → Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω)}
    {u₀ g₀ : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω)}
    (hu : Tendsto u atTop (𝓝 u₀)) (hg : Tendsto g atTop (𝓝 g₀))
    (hw : ∀ n,DeGiorgi.HasWeakPartialDeriv i (g n) (u n) Ω) :
    DeGiorgi.HasWeakPartialDeriv i g₀ u₀ Ω := by
  exact DeGiorgi.HasWeakPartialDeriv.of_eLpNormApprox_p hΩ hp (Lp.memLp u₀) (Lp.memLp g₀) hw
    (fun n => (Lp.memLp (u n)).sub (Lp.memLp u₀))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' u u₀).mp hu)
    (fun n => (Lp.memLp (g n)).sub (Lp.memLp g₀))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' g g₀).mp hg)

/-- A linear derivative map of a genuine bounded solution map is itself
bounded, by the closed graph theorem and distributional uniqueness.
No derivative norm bound or closed-graph premise is assumed. -/
theorem weakDerivativeLinearMap_continuous
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (i : Fin 2)
    (S : X →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω))
    (D : X →ₗ[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω))
    (hD : ∀ x,DeGiorgi.HasWeakPartialDeriv i (D x) (S x) Ω) : Continuous D := by
  apply D.continuous_of_seq_closed_graph
  intro x x₀ g hx hg
  have hS : Tendsto (fun n => S (x n)) atTop (𝓝 (S x₀)) := (S.continuous.tendsto x₀).comp hx
  have hw : DeGiorgi.HasWeakPartialDeriv i g (S x₀) Ω :=
    weakPartial_Lp_limit hΩ hp hS hg (fun n => hD (x n))
  apply Lp.ext
  exact hw.ae_eq hΩ (hD x₀) ((Lp.memLp g).locallyIntegrable (Fact.out : 1 ≤ ENNReal.ofReal p))
    ((Lp.memLp (D x₀)).locallyIntegrable (Fact.out : 1 ≤ ENNReal.ofReal p))

def weakDerivativeContinuousLinearMap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (i : Fin 2)
    (S : X →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω))
    (D : X →ₗ[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω))
    (hD : ∀ x,DeGiorgi.HasWeakPartialDeriv i (D x) (S x) Ω) :
    X →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω) :=
  ⟨D,weakDerivativeLinearMap_continuous hΩ hp i S D hD⟩

@[simp] theorem weakDerivativeContinuousLinearMap_apply
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (i : Fin 2)
    (S : X →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω))
    (D : X →ₗ[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω))
    (hD : ∀ x,DeGiorgi.HasWeakPartialDeriv i (D x) (S x) Ω) (x : X) :
    weakDerivativeContinuousLinearMap hΩ hp i S D hD x = D x := rfl

end RadialPower.ProjectedLinear
