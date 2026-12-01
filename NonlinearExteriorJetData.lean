import NonlinearExteriorChartReturn
import ProjectionClassicalUniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.NonlinearFixedPoint
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual physical jets restricted to points outside moving fixed-radius
cores. Boundary jets are within the original closure; ordinary jets are
asserted only inside the original open domain. -/
structure ActualExteriorC2Bound {N:ℕ} (Ω:Set E) (ξ:Fin N→E) (r α:ℝ)
    (v w:E→ℝ) (A:ℝ) : Prop where
  hclosed:∀x∈closure Ω,(∀i,r ≤ ‖x-ξ i‖)→
    ContDiffWithinAt ℝ 2 v (closure Ω) x ∧ ContDiffWithinAt ℝ 2 w (closure Ω) x
  closed_size:∀x∈closure Ω,(∀i,r ≤ ‖x-ξ i‖)→∀n:ℕ,n ≤ 2→
    ‖iteratedFDerivWithin ℝ n v (closure Ω) x‖+‖iteratedFDerivWithin ℝ n w (closure Ω) x‖ ≤ A
  closed_holder:∀x∈closure Ω,∀y∈closure Ω,(∀i,r ≤ ‖x-ξ i‖)→(∀i,r ≤ ‖y-ξ i‖)→∀n:ℕ,n ≤ 2→
    ‖iteratedFDerivWithin ℝ n v (closure Ω) x-iteratedFDerivWithin ℝ n v (closure Ω) y‖+
    ‖iteratedFDerivWithin ℝ n w (closure Ω) x-iteratedFDerivWithin ℝ n w (closure Ω) y‖ ≤ A*dist x y^α
  hinterior:∀x∈Ω,(∀i,r ≤ ‖x-ξ i‖)→ ContDiffAt ℝ 2 v x ∧ ContDiffAt ℝ 2 w x
  ordinary_size:∀x∈Ω,(∀i,r ≤ ‖x-ξ i‖)→∀n:ℕ,n ≤ 2→
    ‖iteratedFDeriv ℝ n v x‖+‖iteratedFDeriv ℝ n w x‖ ≤ A
  ordinary_holder:∀x∈Ω,∀y∈Ω,(∀i,r ≤ ‖x-ξ i‖)→(∀i,r ≤ ‖y-ξ i‖)→∀n:ℕ,n ≤ 2→
    ‖iteratedFDeriv ℝ n v x-iteratedFDeriv ℝ n v y‖+
    ‖iteratedFDeriv ℝ n w x-iteratedFDeriv ℝ n w y‖ ≤ A*dist x y^α

theorem actualExteriorC2Bound_of_closed {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hu:UniqueDiffOn ℝ (closure Ω)) {ξ:Fin N→E} {r α A:ℝ} {v w:E→ℝ}
    (hreg:∀x∈closure Ω,(∀i,r ≤ ‖x-ξ i‖)→
      ContDiffWithinAt ℝ 2 v (closure Ω) x ∧ ContDiffWithinAt ℝ 2 w (closure Ω) x)
    (hs:∀x∈closure Ω,(∀i,r ≤ ‖x-ξ i‖)→∀n:ℕ,n ≤ 2→
      ‖iteratedFDerivWithin ℝ n v (closure Ω) x‖+‖iteratedFDerivWithin ℝ n w (closure Ω) x‖ ≤ A)
    (hh:∀x∈closure Ω,∀y∈closure Ω,(∀i,r ≤ ‖x-ξ i‖)→(∀i,r ≤ ‖y-ξ i‖)→∀n:ℕ,n ≤ 2→
      ‖iteratedFDerivWithin ℝ n v (closure Ω) x-iteratedFDerivWithin ℝ n v (closure Ω) y‖+
      ‖iteratedFDerivWithin ℝ n w (closure Ω) x-iteratedFDerivWithin ℝ n w (closure Ω) y‖ ≤ A*dist x y^α):
    ActualExteriorC2Bound Ω ξ r α v w A:=by
  have hAt (x:E) (hx:x∈Ω) (hf:∀i,r ≤ ‖x-ξ i‖):ContDiffAt ℝ 2 v x ∧ ContDiffAt ℝ 2 w x:=by
    have hn:closure Ω∈𝓝 x:=Filter.mem_of_superset (hΩ.mem_nhds hx) subset_closure
    exact ⟨((hreg x (subset_closure hx) hf).1).contDiffAt hn,
      ((hreg x (subset_closure hx) hf).2).contDiffAt hn⟩
  have hvj (x:E) (hx:x∈Ω) (hf:∀i,r ≤ ‖x-ξ i‖) (n:ℕ) (hn:n ≤ 2):
      iteratedFDerivWithin ℝ n v (closure Ω) x=iteratedFDeriv ℝ n v x:=
    iteratedFDerivWithin_eq_iteratedFDeriv hu ((hAt x hx hf).1.of_le (by exact_mod_cast hn)) (subset_closure hx)
  have hwj (x:E) (hx:x∈Ω) (hf:∀i,r ≤ ‖x-ξ i‖) (n:ℕ) (hn:n ≤ 2):
      iteratedFDerivWithin ℝ n w (closure Ω) x=iteratedFDeriv ℝ n w x:=
    iteratedFDerivWithin_eq_iteratedFDeriv hu ((hAt x hx hf).2.of_le (by exact_mod_cast hn)) (subset_closure hx)
  refine ⟨hreg,hs,hh,hAt,?_,?_⟩
  · intro x hx hf n hn
    simpa only [hvj x hx hf n hn,hwj x hx hf n hn] using hs x (subset_closure hx) hf n hn
  · intro x hx y hy hf hg n hn
    simpa only [hvj x hx hf n hn,hwj x hx hf n hn,hvj y hy hg n hn,hwj y hy hg n hn] using
      hh x (subset_closure hx) y (subset_closure hy) hf hg n hn

end RadialPower.NonlinearFixedPoint
