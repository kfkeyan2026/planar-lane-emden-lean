import SignedGreenSmoothHarmonicActual
import SignedGreenGlobalInterpolation
import SignedGreenDyadicInterpolation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

open Set Metric InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.SignedGreen

open RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem harmonic_smoothing_gradient_rate {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∀ N : E → ℝ, ContDiff ℝ 1 N →
      ∀ ε B H : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ B → 0 ≤ H →
      (∀ y, |N y| ≤ B) →
      (∀ y ∈ closedBall (0 : E) (R + 1),
        ∀ z ∈ closedBall (0 : E) (R + 1),
          ‖fderiv ℝ N y - fderiv ℝ N z‖ ≤ H * ‖y - z‖ ^ ((3 : ℝ) / 4)) →
      ∀ U V : E → ℝ,
        ContDiffOn ℝ 2 U (closure Ω) →
        ContDiffOn ℝ 2 V (closure Ω) →
        HarmonicOnNhd U Ω → HarmonicOnNhd V Ω →
        EqOn U (mollified N ε) (frontier Ω) →
        EqOn V (mollified N (ε / 2)) (frontier Ω) →
        ∀ x ∈ closure Ω,
          ‖fderivWithin ℝ (U - V) (closure Ω) x‖ ≤
            C * (B + H) * ε ^ ((1 : ℝ) / 4) := by
  obtain ⟨R, D, hR, hD, hsmooth⟩ :=
    harmonic_smoothing_increment_bounds hΩ hΩb hgraph
      (β := (3 : ℝ) / 4) (by norm_num) (by norm_num)
  obtain ⟨J, τ, hJ, hτ, hinterp⟩ :=
    original_domain_uniform_interpolation hΩ hΩb hgraph
      (β := (3 : ℝ) / 4) (by norm_num) (by norm_num)
  have hs : UniqueDiffOn ℝ (closure Ω) :=
    finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph
  let K : ℝ :=
    2 / τ + D * (2 : ℝ) ^ ((3 : ℝ) / 4) * τ ^ ((7 : ℝ) / 4)
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨R, J * K + 1, hR, by positivity, ?_⟩
  intro N hN ε B H hε hε1 hB hH hNb hh U V hU hV hUH hVH hUb hVb
  obtain ⟨hvalue, hjets⟩ :=
    hsmooth N hN ε B H ((3 : ℝ) / 4)
      hε hε1 hB hH (by norm_num) (by norm_num)
      hNb hh U V hU hV hUH hVH hUb hVb
  have hsmall :
      2 * H * ε ^ ((3 : ℝ) / 4) * ε =
        (2 * H) * ε ^ ((7 : ℝ) / 4) := by
    calc
      _ = (2 * H) * (ε ^ ((3 : ℝ) / 4) * ε ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        ring
      _ = (2 * H) * ε ^ ((3 : ℝ) / 4 + 1) := by
        rw [Real.rpow_add hε]
      _ = _ := by norm_num
  have hpower :
      ε ^ ((3 : ℝ) / 4) * ε⁻¹ ^ (3 : ℕ) =
        ε ^ (-(9 : ℝ) / 4) := by
    calc
      _ = ε ^ ((3 : ℝ) / 4) / ε ^ (3 : ℝ) := by
        simp only [div_eq_mul_inv, inv_pow]
        have hnat : ε ^ (3 : ℝ) = ε ^ (3 : ℕ) :=
          Real.rpow_natCast ε 3
        rw [hnat]
      _ = ε ^ ((3 : ℝ) / 4 - 3) :=
        (Real.rpow_sub hε _ _).symm
      _ = _ := by norm_num
  have hbig :
      D * (B + H) * ε ^ ((3 : ℝ) / 4) * ε⁻¹ ^ (3 : ℕ) =
        (D * (B + H)) * ε ^ (-(9 : ℝ) / 4) := by
    rw [mul_assoc, hpower]
  have hholder :
      ActualC2HolderBound ((3 : ℝ) / 4) (closure Ω) (U - V)
        ((D * (B + H)) * ε ^ (-(9 : ℝ) / 4)) := by
    refine ⟨hU.sub hV, ?_, ?_⟩
    · intro x hx
      have h0 := (hjets 0 (by norm_num)).1 x hx
      have h1 := (hjets 1 (by norm_num)).1 x hx
      have h2 := (hjets 2 (by norm_num)).1 x hx
      rw [norm_iteratedFDerivWithin_zero, hbig] at h0
      rw [norm_iteratedFDerivWithin_one (U - V) (hs x hx), hbig] at h1
      rw [hbig] at h2
      exact ⟨h0, h1, h2⟩
    · intro x hx y hy
      have h0 := (hjets 0 (by norm_num)).2 x hx y hy
      have h1 := (hjets 1 (by norm_num)).2 x hx y hy
      have h2 := (hjets 2 (by norm_num)).2 x hx y hy
      have hz :
          ‖(U - V) x - (U - V) y‖ ≤
            (D * (B + H)) * ε ^ (-(9 : ℝ) / 4) *
              dist x y ^ ((3 : ℝ) / 4) := by
        simpa only [← dist_eq_norm, dist_iteratedFDerivWithin_zero, hbig] using h0
      have ho :
          ‖fderivWithin ℝ (U - V) (closure Ω) x -
              fderivWithin ℝ (U - V) (closure Ω) y‖ ≤
            (D * (B + H)) * ε ^ (-(9 : ℝ) / 4) *
              dist x y ^ ((3 : ℝ) / 4) := by
        simpa only [← dist_eq_norm,
          dist_iteratedFDerivWithin_one (U - V) (U - V) (hs x hx) (hs y hy),
          hbig] using h1
      rw [hbig] at h2
      exact ⟨hz, ho, h2⟩
  have htpos : 0 < τ * ε ^ ((3 : ℝ) / 2) :=
    mul_pos hτ (Real.rpow_pos_of_pos hε _)
  have htle : τ * ε ^ ((3 : ℝ) / 2) ≤ τ := by
    calc
      _ ≤ τ * 1 :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_one hε.le hε1 (by norm_num)) hτ.le
      _ = τ := mul_one τ
  have hcoefficient :
      (2 * H) / τ +
          (D * (B + H)) * (2 : ℝ) ^ ((3 : ℝ) / 4) *
            τ ^ ((7 : ℝ) / 4) ≤ K * (B + H) := by
    have hnum : 2 * H ≤ 2 * (B + H) := by
      linarith
    have hdiv : (2 * H) / τ ≤ (2 * (B + H)) / τ :=
      div_le_div_of_nonneg_right hnum hτ.le
    calc
      _ ≤ (2 * (B + H)) / τ +
          (D * (B + H)) * (2 : ℝ) ^ ((3 : ℝ) / 4) *
            τ ^ ((7 : ℝ) / 4) :=
        add_le_add hdiv le_rfl
      _ = K * (B + H) := by
        dsimp [K]
        ring
  intro x hx
  have hi :=
    hinterp (U - V)
      ((2 * H) * ε ^ ((7 : ℝ) / 4))
      ((D * (B + H)) * ε ^ (-(9 : ℝ) / 4))
      (by positivity) (by positivity) hholder
      (fun y hy => by simpa only [Pi.sub_apply, hsmall] using hvalue y hy)
      (τ * ε ^ ((3 : ℝ) / 2)) htpos htle x hx
  have hb :=
    smoothing_bound (delta := ε) (tau := τ)
      (A := 2 * H) (B := D * (B + H))
      hε hε1 hτ (by positivity) (by positivity)
  calc
    ‖fderivWithin ℝ (U - V) (closure Ω) x‖ ≤
        J * (((2 * H) * ε ^ ((7 : ℝ) / 4)) /
          (τ * ε ^ ((3 : ℝ) / 2)) +
          ((D * (B + H)) * ε ^ (-(9 : ℝ) / 4)) *
            (2 * (τ * ε ^ ((3 : ℝ) / 2))) ^ ((3 : ℝ) / 4) *
            (τ * ε ^ ((3 : ℝ) / 2))) := hi
    _ ≤ J * (((2 * H) / τ +
          (D * (B + H)) * (2 : ℝ) ^ ((3 : ℝ) / 4) *
            τ ^ ((7 : ℝ) / 4)) * ε ^ ((1 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left hb hJ.le
    _ ≤ J * ((K * (B + H)) * ε ^ ((1 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcoefficient
          (Real.rpow_nonneg hε.le _)) hJ.le
    _ = (J * K) * ((B + H) * ε ^ ((1 : ℝ) / 4)) := by ring
    _ ≤ (J * K + 1) * ((B + H) * ε ^ ((1 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (J * K + 1) * (B + H) * ε ^ ((1 : ℝ) / 4) := by ring

end RadialPower.SignedGreen
