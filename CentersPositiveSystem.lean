import DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenStrongMin_EG
import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology

namespace RadialPower.CenterSelection

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem nontrivial_nonnegative_lane_emden_positive {Ω : Set E}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) {u v : E → ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hun : ∀ x ∈ Ω, 0 ≤ u x) (hvn : ∀ x ∈ Ω, 0 ≤ v x)
    (hU : ∀ x ∈ Ω, -Laplacian.laplacian u x = (v x) ^ p)
    (hV : ∀ x ∈ Ω, -Laplacian.laplacian v x = (u x) ^ q)
    (hne : ∃ x ∈ Ω, 0 < u x + v x) :
    ∀ x ∈ Ω, 0 < u x ∧ 0 < v x := by
  let w : E → ℝ := fun x => u x + v x
  let c : E → ℝ := fun x => -((v x) ^ p + (u x) ^ q) / (u x + v x)
  have hw : ContDiffOn ℝ 2 w Ω := hu.add hv
  have hwn : ∀ x ∈ Ω, 0 ≤ w x := by
    intro x hx
    exact add_nonneg (hun x hx) (hvn x hx)
  have hc : ∀ x ∈ Ω, c x ≤ (0 : ℝ) := by
    intro x hx
    dsimp [c]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr
        (add_nonneg (Real.rpow_nonneg (hvn x hx) p)
          (Real.rpow_nonneg (hun x hx) q)))
      (add_nonneg (hun x hx) (hvn x hx))
  have hlap : ∀ x ∈ Ω, Laplacian.laplacian w x = c x * w x := by
    intro x hx
    have hadd :
        Laplacian.laplacian w x =
          Laplacian.laplacian u x + Laplacian.laplacian v x := by
      exact (hu.contDiffAt (hΩ.mem_nhds hx)).laplacian_add
        (hv.contDiffAt (hΩ.mem_nhds hx))
    calc
      Laplacian.laplacian w x = -((v x) ^ p + (u x) ^ q) := by
        rw [hadd]
        linarith [hU x hx, hV x hx]
      _ = c x * w x := by
        dsimp [c, w]
        by_cases hz : u x + v x = 0
        · have hu0 : u x = 0 := by
            linarith [hun x hx, hvn x hx]
          have hv0 : v x = 0 := by
            linarith [hun x hx, hvn x hx]
          simp [hu0, hv0, Real.zero_rpow (ne_of_gt hp),
            Real.zero_rpow (ne_of_gt hq)]
        · exact (div_mul_cancel₀ _ hz).symm
  have hwpos : ∀ x ∈ Ω, 0 < w x := by
    intro x hx
    by_contra hpos
    have hz : w x = 0 :=
      le_antisymm (le_of_not_gt hpos) (hwn x hx)
    have hall : ∀ y ∈ Ω, w y = 0 :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.eq_zero_of_nonneg_EG
        hΩ hconn hw hwn hc hlap hx hz
    obtain ⟨y, hy, hypos⟩ := hne
    have hyzero : u y + v y = 0 := hall y hy
    linarith
  intro x hx
  have hsum : 0 < u x + v x := hwpos x hx
  constructor
  · by_contra hpos
    have hu0 : u x = 0 :=
      le_antisymm (le_of_not_gt hpos) (hun x hx)
    have hmin : IsLocalMin u x := by
      change ∀ᶠ y in 𝓝 x, u x ≤ u y
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [hu0]
      exact hun y hy
    have hlap_nonneg : 0 ≤ Laplacian.laplacian u x :=
      DifferentialGeometry.Analysis.laplacian_nonneg_of_localMin
        (hu.contDiffAt (hΩ.mem_nhds hx)) hmin
    have hvpos : 0 < v x := by
      linarith
    have hrpos : 0 < (v x) ^ p := Real.rpow_pos_of_pos hvpos p
    linarith [hU x hx]
  · by_contra hpos
    have hv0 : v x = 0 :=
      le_antisymm (le_of_not_gt hpos) (hvn x hx)
    have hmin : IsLocalMin v x := by
      change ∀ᶠ y in 𝓝 x, v x ≤ v y
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [hv0]
      exact hvn y hy
    have hlap_nonneg : 0 ≤ Laplacian.laplacian v x :=
      DifferentialGeometry.Analysis.laplacian_nonneg_of_localMin
        (hv.contDiffAt (hΩ.mem_nhds hx)) hmin
    have hupos : 0 < u x := by
      linarith
    have hrpos : 0 < (u x) ^ q := Real.rpow_pos_of_pos hupos q
    linarith [hV x hx]

end RadialPower.CenterSelection
