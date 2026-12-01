import LinearClosedC1HigherWitness
import LinearGraphCutoffHigherSource
import SharpGraphLowerSourceHolder
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.Basic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal ContDiff

namespace RadialPower.SharpSchauder

open ProjectedLinear ProjectionBoundaryRegularity ProjectionBoundaryGeometry
open DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem h01_closedC1_holder {Omega : Set E} (hO : IsOpen Omega)
    (hb : Bornology.IsBounded Omega) (hUD : UniqueDiffOn ℝ (closure Omega))
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u Omega)
    (huc : ContDiffOn ℝ 1 u (closure Omega))
    {alpha : ℝ≥0} (ha : 0 < alpha) (ha1 : alpha < 1) :
    ∃ K : ℝ≥0, HolderOnWith K alpha u (closure Omega) := by
  obtain ⟨n, hn, hα⟩ := exists_even_morrey_exponent ha1
  let q : ℝ := ((2 * n : ℕ) : ℝ)
  have hq : 2 < q := by
    dsimp [q]
    exact_mod_cast (show 2 < 2 * n by omega)
  have hβ : 0 ≤ 1 - 2 / q := by
    have : 2 / q < 1 := (div_lt_one (by linarith)).mpr hq
    linarith
  let beta : ℝ≥0 := ⟨1 - 2 / q, hβ⟩
  have hab : alpha ≤ beta := by
    change (alpha : ℝ) ≤ 1 - 2 / q
    exact hα

  have hw : Nonempty (DeGiorgi.MemW1pWitness 2 u Omega) := by
    exact ⟨DeGiorgi.MemW1p.someWitness hu.1⟩
  obtain ⟨w⟩ := hw
  have hwq : WitnessAtExponent (ENNReal.ofReal q) w :=
    witnessAtExponent_of_closedC1 hO hb hUD huc w _
  let wz := h01ZeroWitness hO hu w
  have hwz : WitnessAtExponent (ENNReal.ofReal q) wz :=
    h01ZeroWitness_atExponent hO hu w hwq
  let wq := witnessAtExponent wz hwz

  obtain ⟨B, hB⟩ :=
    hb.isCompact_closure.exists_bound_of_continuousOn
      (continuous_norm.continuousOn :
        ContinuousOn (fun x : E => ‖x‖) (closure Omega))
  let R : ℝ := max B 0 + 1
  have hR : 0 < R := by
    dsimp [R]
    have := le_max_right B 0
    linarith
  have hinside : closure Omega ⊆ ball (0 : E) (2 * R) := by
    intro x hx
    have hxB := hB x hx
    have hxnorm : ‖x‖ ≤ B := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using hxB
    apply mem_ball.mpr
    rw [dist_zero_right]
    dsimp [R]
    have := le_max_left B 0
    have := le_max_right B 0
    linarith

  have wb : DeGiorgi.MemW1pWitness (ENNReal.ofReal q)
      (Omega.indicator u) (ball (0 : E) (8 * R)) := by
    exact wq.restrict isOpen_ball (subset_univ _)

  obtain ⟨CH, CS, hCH, hCS, hmorrey⟩ :=
    morrey_representative_of_W1pWitness_uniform
      (d := 2) hq (x₀ := (0 : E)) (R := 8 * R) (by linarith)
  obtain ⟨v, hv, hvae, hpair, hsup⟩ := hmorrey wb
  have hrad : (8 * R) / 4 = 2 * R := by ring
  rw [hrad] at hvae hpair hsup

  have hOinside : Omega ⊆ ball (0 : E) (2 * R) :=
    subset_closure.trans hinside
  have hvaeO : v =ᵐ[volume.restrict Omega] Omega.indicator u :=
    ae_restrict_of_ae_restrict_of_subset hOinside hvae
  have huvae : u =ᵐ[volume.restrict Omega] v := by
    filter_upwards [hvaeO, ae_restrict_mem hO.measurableSet] with x hx hxO
    simpa only [indicator_of_mem hxO] using hx.symm
  have heqO : EqOn u v Omega :=
    Measure.eqOn_open_of_ae_eq huvae hO
      (huc.continuousOn.mono subset_closure) hv.continuousOn
  have heq : EqOn u v (closure Omega) :=
    heqO.of_subset_closure huc.continuousOn hv.continuousOn
      subset_closure (Subset.rfl)

  let G : ℝ :=
    (eLpNorm (fun z => ‖wb.weakGrad z‖) (ENNReal.ofReal q)
      (volume.restrict (ball (0 : E) (8 * R)))).toReal
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  apply compact_holder_of_morrey_bound hb.isCompact_closure hab
    (mul_nonneg hCH hG)
  intro x hx y hy
  rw [heq hx, heq hy]
  have hp := hpair x (hinside hx) y (hinside hy)
  change |v x - v y| ≤ (CH * G) * dist x y ^ (1 - 2 / q)
  calc
    |v x - v y| ≤ CH * dist x y ^ (1 - 2 / q) * G := by
      simpa only [Real.norm_eq_abs, Nat.cast_ofNat, G] using hp
    _ = (CH * G) * dist x y ^ (1 - 2 / q) := by ring

end RadialPower.SharpSchauder
