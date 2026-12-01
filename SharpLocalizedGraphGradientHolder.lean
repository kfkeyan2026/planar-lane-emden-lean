import SharpHalfBallGradientHolder
import LinearLocalizedGraphHigherPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ContDiff

namespace RadialPower.SharpSchauder
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The original closed-C1 Poisson solution has a genuine Holder first
derivative in its boundary graph coordinates. All higher weak derivatives
are derived internally from the actual localized Poisson equation. -/
theorem localized_graph_actual_gradient_holder (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {Ω : Set E},
      IsOpen Ω → Bornology.IsBounded Ω → UniqueDiffOn ℝ (closure Ω) →
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ → HasCompactSupport χ →
        (∀ t, |deriv χ t| ≤ δ) →
      ∀ {η : E → ℝ}, ContDiff ℝ ∞ η → HasCompactSupport η →
        (∀ x ∈ tsupport η, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP) →
      ∀ {c : E}, 0 ≤ c 1 → ∀ {r : ℝ}, 0 < r →
        EqOn η (fun _ => 1) (ball c r ∩ HP) →
      ∀ {f P : E → ℝ}, Continuous f → ContDiffOn ℝ 1 P (closure Ω) →
        IsH01Poisson Ω f P →
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
          ‖fderivWithin ℝ (P ∘ euclideanGraphLift χ)
            (closedBall c r ∩ {x : E | 0 ≤ x 1}) x‖ ≤ C) ∧
        ∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        ∀ y ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
          ‖fderivWithin ℝ (P ∘ euclideanGraphLift χ)
              (closedBall c r ∩ {x : E | 0 ≤ x 1}) x -
            fderivWithin ℝ (P ∘ euclideanGraphLift χ)
              (closedBall c r ∩ {x : E | 0 ≤ x 1}) y‖ ≤
            C * dist x y ^ (1 - 2 / ((2*n : ℕ) : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hp1 : 1 ≤ ((2*n : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2*n by omega)
  let : Fact (1 ≤ ((2*n : ℕ) : ℝ≥0∞)) := ⟨hp1⟩
  obtain ⟨δ, hδ, hδ1, hhigher⟩ := localized_small_slope_closedC1_poisson_even n hn1
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro Ω hΩ hb hUD χ hχ hχc hs η hη hηc hdom c hc r hr hηone f P hf hPC hP
  obtain ⟨wv, hwv⟩ := hhigher hΩ hb hUD hχ hχc hs hη hηc hdom hf hPC hP
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hg := euclideanGraphLift_contDiff hχ1
  obtain ⟨ho, _, hcl, _⟩ := halfBall_geometry hc hr
  have hmap : MapsTo (euclideanGraphLift χ) (ball c r ∩ HP) Ω := by
    intro x hx
    have hxη : x ∈ tsupport η := subset_closure (by
      show η x ≠ 0
      rw [hηone hx]
      norm_num)
    exact (hdom x hxη).mpr hx.2
  have hmcl : MapsTo (euclideanGraphLift χ)
      (closedBall c r ∩ {x : E | 0 ≤ x 1}) (closure Ω) := by
    rw [← hcl]
    exact closure_minimal (fun x hx => subset_closure (hmap hx))
      (isClosed_closure.preimage hg.continuous)
  have hu : ContDiffOn ℝ 1 (P ∘ euclideanGraphLift χ)
      (closedBall c r ∩ {x : E | 0 ≤ x 1}) :=
    hPC.comp hg.contDiffOn hmcl
  have he : (fun x => η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
      (P ∘ euclideanGraphLift χ) x) =ᵐ[volume.restrict (ball c r ∩ HP)]
      P ∘ euclideanGraphLift χ := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hxS : x ∈ euclideanGraphLift χ ⁻¹' Ω := hmap hx
    rw [hηone hx, indicator_of_mem hxS, one_mul]
  have hW := secondWitnessAtExponent_memWkp hp1
    (isOpen_lt continuous_const (by fun_prop)) wv hwv
  have hp : 2 < ((2*n : ℕ) : ℝ) := by exact_mod_cast (show 2 < 2*n by omega)
  apply halfBall_classical_gradient_holder_of_native hp hc hr hu wv _ he
  simpa only [ENNReal.ofReal_natCast] using hW

end RadialPower.SharpSchauder
