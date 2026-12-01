import NecessaryOriginalStatement
import ReverseBoundedGapSequence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace RadialPower.ReverseBoundedGap
open LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Restoring the finite prefix does not change boundedness on a sequence. -/
theorem sequence_bound_of_eventual_bound (f : ℕ → ℝ)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, f n ≤ C := by
  classical
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let B := ∑ n ∈ Finset.range N, |f n|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨C+B,by linarith,?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (by linarith)
  · have hn' : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hh : |f n| ≤ B := by
      exact Finset.single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg (f k)) hn'
    exact (le_abs_self _).trans (hh.trans (by linarith))

/-- The logarithmic balance is derived from the two actual scale prefactors. -/
theorem actual_sequence_gap_identity {D : PlanarPDE.Domain}
    (s : PositiveLocalSequence D) (n : ℕ) :
    (s.q n-s.p n)*Real.log (s.A n)+
      (s.p n+1)*(Real.log (s.A n)-Real.log (s.B n))=
        Real.log (s.q n/s.p n) :=
  exact_prefactor_gap_identity (s.p_pos n) (s.q_pos n) (s.δ_pos n)
    (s.A_pos n) (s.B_pos n) (s.balance_u n) (s.balance_v n)

/-- In the original necessary-ratio setting, first-order amplitude closeness
and bounded exponent difference are equivalent on the same given sequence.
The common limiting amplitude and the logarithmic identity are both supplied
internally from the actual PDE matching conclusions. -/
theorem actual_bounded_gap_iff_amplitude_gap {D : PlanarPDE.Domain}
    (s : PositiveLocalSequence D) {U V : E → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hu : ∀ K : ℝ,TendstoUniformlyOn s.U U atTop (closedBall (0:E) K))
    (hv : ∀ K : ℝ,TendstoUniformlyOn s.V V atTop (closedBall (0:E) K))
    (hu2 : ∀ x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.U n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x)))
    (hv2 : ∀ x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.V n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 V x)))
    (ht : s.ExtendedOrdinaryTightness)
    (hbu : Tendsto s.boundaryU atTop (𝓝 0))
    (hbv : Tendsto s.boundaryV atTop (𝓝 0))
    (hr : Tendsto (fun n=>s.q n/s.p n) atTop (𝓝 1)) :
    (∃ C : ℝ,0<C ∧ ∀ n,s.p n*|s.A n-s.B n|≤C) ↔
      (∃ C : ℝ,0<C ∧ ∀ n,|s.q n-s.p n|≤C) := by
  obtain ⟨κ,hκ⟩ := s.actual_necessary_mass_amplitude_limits hU hV hu hv hu2 hv2 ht hbu hbv
  have hk : κ=1 := tendsto_nhds_unique hκ.ratio hr
  have hA : Tendsto s.A atTop (𝓝 (Real.exp (1/2))) := by
    have he : (1:ℝ)/(1+κ)=1/2 := by rw [hk]; norm_num
    simpa only [he] using hκ.amplitude_u
  have hB : Tendsto s.B atTop (𝓝 (Real.exp (1/2))) := by
    have he : κ/(1+κ)=1/2 := by rw [hk]; norm_num
    simpa only [he] using hκ.amplitude_v
  have hid : ∀ᶠ n in atTop,
      (s.q n-s.p n)*Real.log (s.A n)+
        (s.p n+1)*(Real.log (s.A n)-Real.log (s.B n))=Real.log (s.q n/s.p n) :=
    Filter.Eventually.of_forall (actual_sequence_gap_identity s)
  constructor
  · rintro ⟨C,hC,h⟩
    exact sequence_bound_of_eventual_bound _
      (bounded_gap_of_common_height s.p s.q s.A s.B s.p_tendsto hA hB hr hid
        ⟨C,hC,Filter.Eventually.of_forall h⟩)
  · rintro ⟨C,hC,h⟩
    exact sequence_bound_of_eventual_bound _
      (common_height_of_bounded_gap s.p s.q s.A s.B s.p_tendsto hA hB hr hid
        ⟨C,hC,Filter.Eventually.of_forall h⟩)

end RadialPower.ReverseBoundedGap
