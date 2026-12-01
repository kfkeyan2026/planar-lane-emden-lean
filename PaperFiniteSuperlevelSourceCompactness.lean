import PaperSourceCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open scoped Topology
namespace PlanarArxiv.Concentration

/-- Simultaneous compactness for the two actual sources at an arbitrary
nonnegative normalization, using only their total-mass bound. -/
theorem solution_scaled_sources_subsequence (D : Domain) (p q s : ℕ → ℝ)
    (hp : ∀n,0<p n) (hq : ∀n,0<q n) (hs : ∀n,0 ≤ s n)
    (Z : ∀n,Solution D (p n) (q n)) {M : ℝ}
    (hM : ∀ᶠn in atTop,
      s n*(∫x in D.region,((Z n).v x)^(p n)) ≤ M ∧
      s n*(∫x in D.region,((Z n).u x)^(q n)) ≤ M) :
    ∃k:ℕ→ℕ,StrictMono k ∧ ∃α β:FiniteMeasure (closure D.region),
      Tendsto (fun n=>Real.toNNReal (s (k n)) • domainPowerClosureFinite D (Z (k n)).v
        (Z (k n)).continuous_v (p (k n)) (hp (k n))) atTop (𝓝 α) ∧
      Tendsto (fun n=>Real.toNNReal (s (k n)) • domainPowerClosureFinite D (Z (k n)).u
        (Z (k n)).continuous_u (q (k n)) (hq (k n))) atTop (𝓝 β) := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  let a := fun n=>s n*(∫x in D.region,((Z n).v x)^(p n))
  let b := fun n=>s n*(∫x in D.region,((Z n).u x)^(q n))
  have ha (n:ℕ) : 0 ≤ a n := mul_nonneg (hs n)
    (domain_positive_power_integral_pos D (Z n).continuous_v (Z n).positive_v (hp n)).le
  have hb (n:ℕ) : 0 ≤ b n := mul_nonneg (hs n)
    (domain_positive_power_integral_pos D (Z n).continuous_u (Z n).positive_u (hq n)).le
  let μ := fun n=>domainPowerClosureProbability D (Z n).v (Z n).continuous_v
    (Z n).positive_v (p n) (hp n)
  let ν := fun n=>domainPowerClosureProbability D (Z n).u (Z n).continuous_u
    (Z n).positive_u (q n) (hq n)
  obtain ⟨k,hk,α,β,hα,hβ⟩ := scaled_probability_pair_subsequence μ ν a b ha hb hM
  refine ⟨k,hk,α,β,?_,?_⟩
  · convert hα using 1
    funext n
    rw [domainPowerClosureFinite_eq_mass_smul D (Z (k n)).continuous_v
      (Z (k n)).positive_v (hp (k n)),smul_smul,Real.toNNReal_mul (hs (k n))]
  · convert hβ using 1
    funext n
    rw [domainPowerClosureFinite_eq_mass_smul D (Z (k n)).continuous_u
      (Z (k n)).positive_u (hq (k n)),smul_smul,Real.toNNReal_mul (hs (k n))]

end PlanarArxiv.Concentration
