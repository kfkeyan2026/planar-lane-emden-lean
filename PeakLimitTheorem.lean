import PeakRatioLimits
import PeakEndpointLimits

open Set Filter
open scoped Topology

namespace PlanarPDE

/-- The complete maximum-value selection theorem (5.3), including extended
lower limits, all three ratio limits, and the independent bounded-peak endpoints. -/
theorem peak_limit_selection {D : Domain} (t : Torsion D) {p q : ℕ → ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    (1 ≤ liminf (fun n => ENNReal.ofReal (uniformNorm D (s n).u)) atTop ∧
      1 ≤ liminf (fun n => ENNReal.ofReal (uniformNorm D (s n).v)) atTop) ∧
    (∀ M N : ℝ,
      Tendsto (fun n => uniformNorm D (s n).u) atTop (𝓝 M) →
      Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 N) → 1 < M*N →
      (1 ≤ M ∧ 1 ≤ N) ∧
      (1 < M → 1 < N → Tendsto (fun n => q n/p n) atTop (𝓝 (Real.log N/Real.log M))) ∧
      (M = 1 → 1 < N → Tendsto (fun n => q n/p n) atTop atTop) ∧
      (1 < M → N = 1 → Tendsto (fun n => q n/p n) atTop (𝓝 0)) ∧
      (1 < M ∧ 1 < N ∨ M = 1 ∧ 1 < N ∨ 1 < M ∧ N = 1)) ∧
    (Tendsto (fun n => q n/p n) atTop atTop →
      BddAbove (Set.range (fun n => uniformNorm D (s n).v)) →
      Tendsto (fun n => uniformNorm D (s n).u) atTop (𝓝 1)) ∧
    (Tendsto (fun n => q n/p n) atTop (𝓝 0) →
      BddAbove (Set.range (fun n => uniformNorm D (s n).u)) →
      Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 1)) := by
  refine ⟨solution_peaks_liminf_ge_one t s hp hq,
    fun _ _ hM hN hprod => maximum_limits_select_exponent_ratio t s hp hq hM hN hprod,?_,?_⟩
  · rintro hr ⟨K,hK⟩
    exact endpoint_peak_tendsto_one_of_ratio_atTop t s hp hq hr (fun n => hK (mem_range_self n))
  · rintro hr ⟨K,hK⟩
    exact endpoint_peak_tendsto_one_of_ratio_zero t s hp hq hr (fun n => hK (mem_range_self n))

end PlanarPDE

#print axioms PlanarPDE.peak_limit_selection
