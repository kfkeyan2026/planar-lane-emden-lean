import LinearHigherFiniteCover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every finite exponent follows from actual even-exponent physical patches.
The exponent-dependent finite cover is chosen by compactness, and the same
global weak derivatives are then lowered on the finite-measure domain. -/
theorem memWkp_two_all_finite_of_local_even {Ω : Set E} (hΩ : IsOpen Ω)
    (hc : IsCompact (closure Ω)) {u : E → ℝ}
    (hloc : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ closure Ω,
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∃ w : DeGiorgi.MemW1pWitness 2 u (Ω ∩ U),
          SecondWitnessAtExponent (2*n : ℕ) w)
    {r : ℝ} (hr : 1 < r) : MemWkp 2 (ENNReal.ofReal r) u Ω := by
  have hb : Bornology.IsBounded Ω := hc.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨n,hn⟩ := exists_nat_gt r
  have hn1 : 1 ≤ n := by exact_mod_cast (hr.trans hn).le
  obtain ⟨w,hw⟩ := higher_second_of_local_on_compact_closure hΩ hc (hloc n hn1)
  let wp := witnessAtExponent w hw.1
  have hs : ∀ i : Fin 2, DeGiorgi.MemW1p (2*n : ℕ) (fun x => wp.weakGrad x i) Ω := by
    intro i
    obtain ⟨wd,hd⟩ := hw.2 i
    exact (witnessAtExponent wd hd).memW1p
  apply second_weak_derivatives_mono_exponent hΩ wp hs
  · simpa using ENNReal.ofReal_le_ofReal hr.le
  · have hrn : r ≤ ((2*n : ℕ):ℝ) := by
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      linarith
    simpa using ENNReal.ofReal_le_ofReal hrn

end RadialPower.ProjectedLinear
