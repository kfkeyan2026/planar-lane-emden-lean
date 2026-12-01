import ProjectionHalfPlaneMorrey
import ProjectionClassicalHalfBall
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace RadialPower.SharpSchauder

open RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => UpperHalfPlane

theorem halfPlane_actual_morrey_uniform {p : ℝ} (hp : 2 < p)
    {c : E} (hc : 0 ≤ c 1) {r : ℝ} (hr : 0 < r) :
    ∃ CH CS : ℝ, 0 ≤ CH ∧ 0 ≤ CS ∧ ∀ {f F : E → ℝ}
      (w : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) f HP),
      ContinuousOn F (closedBall c r ∩ {x : E | 0 ≤ x 1}) →
      (F =ᵐ[volume.restrict (ball c r ∩ HP)] f) →
      (∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
       ∀ y ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        ‖F x-F y‖ ≤ CH * dist x y ^ (1-2/p) *
          (eLpNorm w.weakGrad (ENNReal.ofReal p) (volume.restrict HP)).toReal) ∧
      (∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1}, ‖F x‖ ≤ CS *
        ((eLpNorm f (ENNReal.ofReal p) (volume.restrict HP)).toReal +
         (eLpNorm w.weakGrad (ENNReal.ofReal p) (volume.restrict HP)).toReal)) := by
  obtain ⟨CH, CS, hCH, hCS, hbound⟩ :=
    halfPlane_morrey_representative_uniform hp
      (x₀ := c) (R := 8 * r) (by linarith)
  refine ⟨CH, CS, hCH, hCS, ?_⟩
  intro f F w hF hFae
  obtain ⟨v, hv, hvae, hpair, hsup⟩ := hbound w
  have hrad : (8 * r) / 4 = 2 * r := by ring
  rw [hrad] at hvae hpair hsup
  have hsmall :
      ball c r ∩ HP ⊆ closedBall c r ∩ {x : E | 0 ≤ x 1} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · exact mem_closedBall.mpr (le_of_lt (mem_ball.mp hx.1))
    · exact le_of_lt (show 0 < x 1 from hx.2)
  have hlarge : ball c r ∩ HP ⊆ ball c (2 * r) ∩ HP := by
    intro x hx
    refine ⟨mem_ball.mpr ?_, hx.2⟩
    have hdist := mem_ball.mp hx.1
    linarith
  have hvae' : v =ᵐ[volume.restrict (ball c r ∩ HP)] f :=
    ae_restrict_of_ae_restrict_of_subset hlarge hvae
  obtain ⟨hopen, _, hclosure, _⟩ := halfBall_geometry hc hr
  have hopen' : IsOpen (ball c r ∩ HP) := by
    exact hopen
  have hclosure' :
      closure (ball c r ∩ HP) =
        closedBall c r ∩ {x : E | 0 ≤ x 1} := by
    exact hclosure
  have heqOpen : EqOn F v (ball c r ∩ HP) :=
    Measure.eqOn_open_of_ae_eq (hFae.trans hvae'.symm) hopen'
      (hF.mono hsmall) hv.continuousOn
  have heq : EqOn F v (closedBall c r ∩ {x : E | 0 ≤ x 1}) :=
    heqOpen.of_subset_closure hF hv.continuousOn hsmall
      (by rw [hclosure'])
  have hinside :
      closedBall c r ∩ {x : E | 0 ≤ x 1} ⊆ ball c (2 * r) := by
    intro x hx
    have hdist := mem_closedBall.mp hx.1
    exact mem_ball.mpr (by linarith)
  constructor
  · intro x hx y hy
    rw [heq hx, heq hy]
    exact hpair x (hinside hx) y (hinside hy)
  · intro x hx
    rw [heq hx]
    exact hsup x (hinside hx)

end RadialPower.SharpSchauder
