import CentersPositiveSystem

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarPDE.DiskAllPositive

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The strong minimum principle for a genuinely superharmonic nonnegative
function. The zeroth-order coefficient is constructed, including at zeros. -/
theorem superharmonic_zero_rigidity {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w Ω) (hn : ∀ x ∈ Ω, 0 ≤ w x)
    (hl : ∀ x ∈ Ω, Laplacian.laplacian w x ≤ 0)
    {x : E} (hx : x ∈ Ω) (hz : w x = 0) : ∀ y ∈ Ω, w y = 0 := by
  let c : E → ℝ := fun y => Laplacian.laplacian w y / w y
  have hc : ∀ y ∈ Ω, c y ≤ 0 := by
    intro y hy
    exact div_nonpos_of_nonpos_of_nonneg (hl y hy) (hn y hy)
  have heq : ∀ y ∈ Ω, Laplacian.laplacian w y = c y * w y := by
    intro y hy
    by_cases hwy : w y = 0
    · have hmin : IsLocalMin w y := by
        change ∀ᶠ z in 𝓝 y, w y ≤ w z
        filter_upwards [hΩ.mem_nhds hy] with z hzz
        simpa only [hwy] using hn z hzz
      have hnonneg := DifferentialGeometry.Analysis.laplacian_nonneg_of_localMin
        (hw.contDiffAt (hΩ.mem_nhds hy)) hmin
      have hzero : Laplacian.laplacian w y = 0 := le_antisymm (hl y hy) hnonneg
      simp only [c, hwy, hzero, zero_div, mul_zero]
    · exact (div_mul_cancel₀ _ hwy).symm
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.eq_zero_of_nonneg_EG
    hΩ hconn hw hn hc heq hx hz

/-- Nontrivial nonnegative superharmonic functions are strictly positive. -/
theorem superharmonic_strict_positive {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w Ω) (hn : ∀ x ∈ Ω, 0 ≤ w x)
    (hl : ∀ x ∈ Ω, Laplacian.laplacian w x ≤ 0)
    (hne : ∃ y ∈ Ω, 0 < w y) : ∀ x ∈ Ω, 0 < w x := by
  intro x hx
  by_contra hh
  have hz : w x = 0 := le_antisymm (le_of_not_gt hh) (hn x hx)
  have hall := superharmonic_zero_rigidity hΩ hconn hw hn hl hx hz
  obtain ⟨y, hy, hyp⟩ := hne
  linarith [hall y hy]

end PlanarPDE.DiskAllPositive
