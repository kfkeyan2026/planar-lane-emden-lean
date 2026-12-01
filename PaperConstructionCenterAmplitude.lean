import PaperConstructionCorrectedCoreBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal

open Set Filter Metric RadialShooting
open scoped Topology BoundedContinuousFunction

namespace PlanarArxiv.Construction

open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_family_center_amplitude_rate {N : Nat} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg η M Cc : Real} {χ : Real → Real}
    {K : Set (Fin N → E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    (hη : 0 < η) (hM : 0 < M)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω) :
    ∃ P C : Real, 0 < P ∧ 0 < C ∧
      ∀ p : Real, P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
        let d := a.d t
        let L := d.p * concentrationRate d.κ + (d.z i).1
        |a.correctedU t (d.ξ i) - amplitudeU d.p (d.κ * d.p) L| +
          |a.correctedV t (d.ξ i) - amplitudeV d.p (d.κ * d.p) L| ≤ C / p := by
  obtain ⟨D, hD, hnorm⟩ := actual_corrected_normalized_core_data
    (K := K) hΩ hb hgraph hk₀ hk hρ hH hCg hCg hm hη hM
  obtain ⟨P₀, hP₀, hamp⟩ :=
    actual_amplitudes_uniform_limit hk₀ hk hH 1 (by norm_num)
  obtain ⟨P₁, hP₁, hshift⟩ := hJ.uniform_shift hk₀ hk hH
  let F : ℝ := Real.exp 1 + 1
  let J : ℝ := F * (1 + 1 / k₀)
  let S : ℝ := |l| + |u| + D
  let C : ℝ := J * (S + D + 1)
  have hF : 0 < F := by dsimp [F]; positivity
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨P₀ + P₁, C, by positivity, hC, ?_⟩
  intro p hpP a t i
  let d := a.d t
  let L := d.p * concentrationRate d.κ + (d.z i).1
  change
    |a.correctedU t (d.ξ i) - amplitudeU d.p (d.κ * d.p) L| +
      |a.correctedV t (d.ξ i) - amplitudeV d.p (d.κ * d.p) L| ≤ C / p
  have hdp : d.p = p := a.hdp t
  have hp₀ : P₀ ≤ d.p := by rw [hdp]; linarith
  have hp₁ : P₁ ≤ d.p := by rw [hdp]; linarith
  obtain ⟨hp2, hq2, hamp'⟩ :=
    hamp d.p d.κ (d.z i).1 hp₀ d.hκ (d.hz i).1
  have hp : 0 < d.p := by linarith
  have hκ : 0 < d.κ := hk₀.trans_le d.hκ.1
  have hq : 0 < d.κ * d.p := by positivity
  have hx : d.ξ i ∈ ball (d.ξ i) (3 * ρ) := by
    simp only [mem_ball, dist_self]
    positivity
  have hx4 : d.ξ i ∈ ball (d.ξ i) (4 * ρ) := by
    simp only [mem_ball, dist_self]
    positivity
  have hxΩ : d.ξ i ∈ Ω := by
    have hξ : d.ξ = t.2.val := a.hdx t
    apply hinside t.2.val t.2.property i
    simpa only [hξ] using hx4
  let A := amplitudeU d.p (d.κ * d.p) L
  let B := amplitudeV d.p (d.κ * d.p) L
  let sol := matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
  let eU :=
    actualNormalizedU hΩ hb hgraph d.p d.κ d.hp d.hq
      d.ξ d.z d.RU i (d.ξ i) +
      (d.κ * d.p / A) * closedDatumExtension (a.z t).1 (d.ξ i)
  let eV :=
    actualNormalizedV hΩ hb hgraph d.p d.κ d.hp d.hq
      d.ξ d.z d.RV i (d.ξ i) +
      (d.p / B) * closedDatumExtension (a.z t).2 (d.ξ i)
  have hn := hnorm d hp2 hq2 (a.z t) (a.small t) i (d.ξ i) hx hxΩ
  change
    |eU| + |eV| ≤ D ∧
      d.sumU (d.ξ i) + closedDatumExtension (a.z t).1 (d.ξ i) =
        (A / (d.κ * d.p)) *
          (d.κ * d.p +
            sol.u ((Real.exp (-L))⁻¹ * ‖d.ξ i - d.ξ i‖) + eU) ∧
      d.sumV (d.ξ i) + closedDatumExtension (a.z t).2 (d.ξ i) =
        (B / d.p) *
          (d.p + sol.v ((Real.exp (-L))⁻¹ * ‖d.ξ i - d.ξ i‖) + eV) at hn
  simp only [sub_self, norm_zero, mul_zero] at hn
  have hu0 :
      sol.u 0 = massRatioParameter globalSolution d.κ + (d.z i).2 / d.p :=
    sol.initial_u
  have hv0 : sol.v 0 = 0 := sol.initial_v
  have hs := hshift d.p d.κ (d.z i).2 hp₁ d.hκ (d.hz i).2
  have hcentral : |sol.u 0| ≤ |l| + |u| := by
    rw [hu0]
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le l, abs_nonneg u, hs.1]
    · linarith [le_abs_self u, abs_nonneg l, hs.2]
  have heu : |eU| ≤ D := by linarith [hn.1, abs_nonneg eV]
  have hev : |eV| ≤ D := by linarith [hn.1, abs_nonneg eU]
  have harg : |sol.u 0 + eU| ≤ S := by
    exact (abs_add_le _ _).trans (by dsimp [S]; linarith)
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have heU : Real.exp (1 / (1 + d.κ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have heV : Real.exp (d.κ / (1 + d.κ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hAF : A ≤ F := by
    dsimp [A, B, L, F] at *
    linarith [le_abs_self
      (amplitudeU d.p (d.κ * d.p)
        (d.p * concentrationRate d.κ + (d.z i).1) -
        Real.exp (1 / (1 + d.κ))),
      abs_nonneg
      (amplitudeV d.p (d.κ * d.p)
        (d.p * concentrationRate d.κ + (d.z i).1) -
        Real.exp (d.κ / (1 + d.κ)))]
  have hBF : B ≤ F := by
    dsimp [A, B, L, F] at *
    linarith [le_abs_self
      (amplitudeV d.p (d.κ * d.p)
        (d.p * concentrationRate d.κ + (d.z i).1) -
        Real.exp (d.κ / (1 + d.κ))),
      abs_nonneg
      (amplitudeU d.p (d.κ * d.p)
        (d.p * concentrationRate d.κ + (d.z i).1) -
        Real.exp (1 / (1 + d.κ)))]
  have hcoefU : A / d.κ ≤ J := by
    calc
      A / d.κ ≤ A / k₀ :=
        div_le_div_of_nonneg_left hA.le hk₀ d.hκ.1
      _ ≤ F / k₀ := div_le_div_of_nonneg_right hAF hk₀.le
      _ ≤ J := by
        dsimp [J]
        rw [mul_add, mul_one, mul_one_div]
        linarith
  have hcoefV : B ≤ J := by
    apply hBF.trans
    dsimp [J]
    rw [mul_add, mul_one, mul_one_div]
    linarith [div_nonneg hF.le hk₀.le]
  have hidU :
      a.correctedU t (d.ξ i) - A =
        (A / d.κ) * (sol.u 0 + eU) / d.p := by
    change
      (d.sumU (d.ξ i) + closedDatumExtension (a.z t).1 (d.ξ i)) - A = _
    rw [hn.2.1]
    field_simp
    ring
  have hidV :
      a.correctedV t (d.ξ i) - B = B * eV / d.p := by
    change
      (d.sumV (d.ξ i) + closedDatumExtension (a.z t).2 (d.ξ i)) - B = _
    rw [hn.2.2, hv0]
    field_simp
    ring
  have hrateU : |a.correctedU t (d.ξ i) - A| ≤ J * S / d.p := by
    rw [hidU, abs_div, abs_mul, abs_of_pos hp,
      abs_of_nonneg (div_nonneg hA.le hκ.le)]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left harg (div_nonneg hA.le hκ.le)).trans
        (mul_le_mul_of_nonneg_right hcoefU hS.le)) hp.le
  have hrateV : |a.correctedV t (d.ξ i) - B| ≤ J * D / d.p := by
    rw [hidV, abs_div, abs_mul, abs_of_pos hp, abs_of_pos hB]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hev hB.le).trans
        (mul_le_mul_of_nonneg_right hcoefV hD.le)) hp.le
  change |a.correctedU t (d.ξ i) - A| +
    |a.correctedV t (d.ξ i) - B| ≤ C / p
  calc
    _ ≤ J * S / d.p + J * D / d.p := add_le_add hrateU hrateV
    _ = (J * S + J * D) / d.p := (add_div _ _ _).symm
    _ ≤ C / d.p := by
      apply div_le_div_of_nonneg_right _ hp.le
      dsimp [C]
      nlinarith
    _ = C / p := by rw [hdp]

end PlanarArxiv.Construction
