import SharpClosedDataTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- All original coefficients, test weights, sources and representatives
may be replaced by pointwise equal closed-domain functions. The same finite
multiplier and all prescribed moments are retained. -/
theorem ContinuousPrescribedCoupledSolution.congr_closed {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω)
    {a b a' b' f g u v f' g' u' v' : E → ℝ}
    {q q' : ι → E → ℝ} {c r : ι → ℝ}
    (h : ContinuousPrescribedCoupledSolution Ω a b q f g u v c r)
    (ha : EqOn a a' (closure Ω)) (hb : EqOn b b' (closure Ω))
    (hq : ∀ i, EqOn (q i) (q' i) (closure Ω))
    (hf : EqOn f f' (closure Ω)) (hg : EqOn g g' (closure Ω))
    (hu : EqOn u u' (closure Ω)) (hv : EqOn v v' (closure Ω)) :
    ContinuousPrescribedCoupledSolution Ω a' b' q' f' g' u' v' c r := by
  have huAE : u =ᵐ[volume.restrict Ω] u' := by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact hu (subset_closure hx)
  have hvAE : v =ᵐ[volume.restrict Ω] v' := by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact hv (subset_closure hx)
  have hsum (x : E) (hx : x ∈ Ω) :
      (∑ i, c i*q i x) = ∑ i, c i*q' i x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hq i (subset_closure hx)]
  refine ⟨h.hu.congr (fun x hx => (hu hx).symm),
    h.hv.congr (fun x hx => (hv hx).symm), ?_, ?_, ?_⟩
  · apply isH01Poisson_source_congr hΩ (h.hPu.congr_ae huAE)
    intro x hx
    dsimp only
    rw [ha (subset_closure hx), hv (subset_closure hx),
      hf (subset_closure hx), hsum x hx]
  · apply isH01Poisson_source_congr hΩ (h.hPv.congr_ae hvAE)
    intro x hx
    dsimp only
    rw [hb (subset_closure hx), hu (subset_closure hx),
      hg (subset_closure hx), hsum x hx]
  · intro i
    calc
      (∫ x in Ω, q' i x*(u' x+v' x)) = (∫ x in Ω, q i x*(u x+v x)) := by
        apply integral_congr_ae
        filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
        rw [hq i (subset_closure hx), hu (subset_closure hx), hv (subset_closure hx)]
      _ = r i := h.horth i

end RadialPower.ProjectedLinear
