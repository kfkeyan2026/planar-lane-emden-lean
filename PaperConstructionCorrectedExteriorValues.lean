import PaperNonlinearClosedCorrectedPoisson
import PaperNonlinearExteriorLaplacian
import NonlinearExteriorPowerJets
import LinearPhysicalTailDecomposition
import PaperResidualExteriorUniform
import LinearTestingSourceBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal

open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction

namespace PlanarArxiv.Construction

open LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_corrected_exterior_value_source_bound {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω)
    (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hη : 0 < η)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1)
    (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
        P ≤ d.p →
        ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
        ∀ c : Fin N × Fin 2 → ℝ,
        let a := (Real.exp (-(d.p * concentrationRate d.κ))) ^ η
        ‖z‖ ≤ M * a →
        (∑ j, |c j|) ≤ Cc * a / d.p →
        ∀ x ∈ closure Ω, (∀ i, r ≤ ‖x - d.ξ i‖) →
        let U := d.sumU x + closedDatumExtension z.1 x
        let V := d.sumV x + closedDatumExtension z.2 x
        let Q := ∑ j, c j * d.testingWeight χ j x
        |U| + |V| + |(max V 0) ^ d.p + Q| +
          |(max U 0) ^ (d.κ * d.p) + Q| ≤ C / d.p := by
  let ρ' : ℝ := min ρ r
  have hρ' : 0 < ρ' := lt_min hρ hr
  have hinside' : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ') ⊆ Ω := by
    intro ξ hξ i
    exact (ball_subset_ball (by
      dsimp [ρ']
      nlinarith only [min_le_left ρ r])).trans (hinside ξ hξ i)
  obtain ⟨P₀, A, hP₀, hA, hsums⟩ :=
    uniform_actual_projected_sums_exterior hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm
      hρ' hH hK hinside'
  let lam0 : ℝ := k₀ / (2 * (1 + k₁))
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  have hlam0 : 0 < lam0 := by
    dsimp [lam0]
    positivity
  let D : ℝ := 1 / (lam0 * η)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  let C₀ : ℝ := M * D
  have hC₀ : 0 < C₀ := mul_pos hM hD
  obtain ⟨P₁, hP₁, hjets⟩ :=
    uniform_small_power_two_jets (C := A) (C₀ := C₀)
      (k₀ := k₀) (k₁ := k₁) (M := 1)
      hA.le hC₀.le hk₀ (by norm_num)
  let B : ℝ := 1 + (N : ℝ) / r ^ 2
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine ⟨max P₀ (max P₁ D), A + 2 * C₀ + 1 + 512 * B * Cc,
    hP₀.trans_le (le_max_left _ _), by positivity, ?_⟩
  intro d hP z c
  dsimp only
  intro hz hc x hx hfar
  have hp₀ : P₀ ≤ d.p := (le_max_left _ _).trans hP
  have hp₁ : P₁ ≤ d.p :=
    (le_max_left P₁ D).trans ((le_max_right _ _).trans hP)
  have hDp : D ≤ d.p :=
    (le_max_right P₁ D).trans ((le_max_right _ _).trans hP)
  have hp : 0 < d.p := hP₀.trans_le hp₀
  have hlam : lam0 ≤ concentrationRate d.κ := by
    exact (concentrationRate_compact_bounds hk₀ d.hκ).2.1
  let a : ℝ := (Real.exp (-(d.p * concentrationRate d.κ))) ^ η
  have ha : a ≤ D / d.p := by
    exact exponential_power_inverse_bound hp hlam0 hlam hη
  have ha1 : a ≤ 1 := by
    exact ha.trans ((div_le_one hp).mpr hDp)
  have hsum : |d.sumU x| + |d.sumV x| ≤ A / d.p := by
    have hh := (hsums d.p d.κ hp₀ d.hκ).2.2
      d.hp d.hq d.ξ d.hξ d.z d.RU d.RV d.hz d.hspec x hx
      (fun i => (min_le_right ρ r).trans (hfar i))
    exact hh.2.2
  have hznorm : ‖z‖ ≤ C₀ / d.p := by
    calc
      ‖z‖ ≤ M * a := hz
      _ ≤ M * (D / d.p) := mul_le_mul_of_nonneg_left ha hM.le
      _ = C₀ / d.p := by dsimp [C₀]; ring
  have hzu : |closedDatumExtension z.1 x| ≤ C₀ / d.p := by
    have he : |closedDatumExtension z.1 x| ≤ ‖z.1‖ := by
      rw [closedDatumExtension_apply _ x hx]
      exact z.1.norm_coe_le_norm ⟨x, hx⟩
    exact he.trans ((norm_fst_le z).trans hznorm)
  have hzv : |closedDatumExtension z.2 x| ≤ C₀ / d.p := by
    have he : |closedDatumExtension z.2 x| ≤ ‖z.2‖ := by
      rw [closedDatumExtension_apply _ x hx]
      exact z.2.norm_coe_le_norm ⟨x, hx⟩
    exact he.trans ((norm_snd_le z).trans hznorm)
  have hvalues :
      |d.sumU x + closedDatumExtension z.1 x| +
        |d.sumV x + closedDatumExtension z.2 x| ≤
          (A + 2 * C₀) / d.p := by
    have hu := abs_add_le (d.sumU x) (closedDatumExtension z.1 x)
    have hv := abs_add_le (d.sumV x) (closedDatumExtension z.2 x)
    calc
      _ ≤ (|d.sumU x| + |d.sumV x|) +
          |closedDatumExtension z.1 x| + |closedDatumExtension z.2 x| := by
            linarith only [hu, hv]
      _ ≤ A / d.p + C₀ / d.p + C₀ / d.p :=
        add_le_add (add_le_add hsum hzu) hzv
      _ = _ := by ring
  have hjet := (hjets d.p d.κ hp₁ d.hκ).2.2
    (d.sumU x) (d.sumV x)
    (closedDatumExtension z.1 x) (closedDatumExtension z.2 x)
    hsum hzu hzv
  have hpowers :
      |(max (d.sumV x + closedDatumExtension z.2 x) 0) ^ d.p| +
        |(max (d.sumU x + closedDatumExtension z.1 x) 0) ^ (d.κ * d.p)| ≤
          Real.exp (-d.p) := by
    simp only [neg_one_mul] at hjet
    linarith only [hjet,
      abs_nonneg (deriv (fun t : ℝ => (max t 0) ^ d.p)
        (d.sumV x + closedDatumExtension z.2 x)),
      abs_nonneg (deriv (fun t : ℝ => (max t 0) ^ (d.κ * d.p))
        (d.sumU x + closedDatumExtension z.1 x)),
      abs_nonneg (deriv (deriv (fun t : ℝ => (max t 0) ^ d.p))
        (d.sumV x + closedDatumExtension z.2 x)),
      abs_nonneg (deriv (deriv (fun t : ℝ => (max t 0) ^ (d.κ * d.p)))
        (d.sumU x + closedDatumExtension z.1 x))]
  have hexp : Real.exp (-d.p) ≤ 1 / d.p := by
    rw [Real.exp_neg]
    simpa only [one_div] using
      (one_div_le_one_div_of_le hp
        (show d.p ≤ Real.exp d.p by
          linarith only [Real.add_one_le_exp d.p]))
  have hsource := hpowers.trans hexp
  let δ : Fin N → ℝ :=
    fun i => Real.exp (-(d.p * concentrationRate d.κ + (d.z i).1))
  have hδ : ∀ i, 0 < δ i := fun i => Real.exp_pos _
  have hw : residualWeight σ δ d.ξ x ≤ B :=
    residualWeight_exterior_bound hσ hr δ hδ d.ξ hfar
  have htesting (j : Fin N × Fin 2) : |d.testingWeight χ j x| ≤ 256 * B := by
    have ht := translationTestingWeight_residual_bound
      hχb hσ2 δ hδ d.ξ j.1 j.2 x
    change |translationTestingWeight χ (δ j.1) (d.ξ j.1) j.2 x| ≤ 256 * B
    exact ht.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hw
        (by norm_num : (0 : ℝ) ≤ 256))
  have hc' : (∑ j, |c j|) ≤ Cc / d.p := by
    exact hc.trans (div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha1 hCc) hp.le)
  have hQ : |∑ j, c j * d.testingWeight χ j x| ≤ (256 * B * Cc) / d.p := by
    calc
      _ ≤ ∑ j, |c j * d.testingWeight χ j x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |c j| * |d.testingWeight χ j x| := by
        simp only [abs_mul]
      _ ≤ ∑ j, |c j| * (256 * B) :=
        Finset.sum_le_sum (fun j _ =>
          mul_le_mul_of_nonneg_left (htesting j) (abs_nonneg _))
      _ = (∑ j, |c j|) * (256 * B) := by rw [Finset.sum_mul]
      _ ≤ (Cc / d.p) * (256 * B) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by ring
  have hfirst := abs_add_le
    ((max (d.sumV x + closedDatumExtension z.2 x) 0) ^ d.p)
    (∑ j, c j * d.testingWeight χ j x)
  have hsecond := abs_add_le
    ((max (d.sumU x + closedDatumExtension z.1 x) 0) ^ (d.κ * d.p))
    (∑ j, c j * d.testingWeight χ j x)
  calc
    _ ≤ (A + 2 * C₀) / d.p + 1 / d.p +
        2 * ((256 * B * Cc) / d.p) := by
          linarith only [hvalues, hsource, hQ, hfirst, hsecond]
    _ = (A + 2 * C₀ + 1 + 512 * B * Cc) / d.p := by ring

end PlanarArxiv.Construction
