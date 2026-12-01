import PaperCentersNormalizedBackgroundValue
import NonlinearExponentialSmallness
import PaperActualReducedFamilyData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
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

/-- The literal corrected solution has a uniformly bounded normalized error
throughout each fixed physical core, including its expanding rescaled tail. -/
theorem actual_corrected_normalized_core_data {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m η M : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hm : 2 < m)
    (hη : 0 < η) (hM : 0 < M) {K : Set (Fin N → E)} :
    ∃ D : ℝ, 0 < D ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      2 ≤ d.p → 2 ≤ d.κ*d.p →
      ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η →
      ∀ i x, x ∈ ball (d.ξ i) (3*ρ) → x ∈ Ω →
        let L := d.p*concentrationRate d.κ+(d.z i).1
        let δ := Real.exp (-L)
        let U := amplitudeU d.p (d.κ*d.p) L
        let V := amplitudeV d.p (d.κ*d.p) L
        let r := δ⁻¹*‖x-d.ξ i‖
        let sol := matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
        let eU := actualNormalizedU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x+
          (d.κ*d.p/U)*closedDatumExtension z.1 x
        let eV := actualNormalizedV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x+
          (d.p/V)*closedDatumExtension z.2 x
        |eU|+|eV| ≤ D ∧
        d.sumU x+closedDatumExtension z.1 x=(U/(d.κ*d.p))*(d.κ*d.p+sol.u r+eU) ∧
        d.sumV x+closedDatumExtension z.2 x=(V/d.p)*(d.p+sol.v r+eV) := by
  obtain ⟨C,hC,hbg⟩ := uniform_actual_normalized_bounds (n := N) hΩ hb hgraph hk₀ hk hH hCg hCr
  let b : ℝ := Real.exp (-(2*H+2/k₀+2*k₁+1))
  have hb0 : 0 < b := Real.exp_pos _
  let lam : ℝ := k₀/(2*(1+k₁))
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let T : ℝ := 1/(lam*η)
  have hT : 0 < T := by dsimp [T]; positivity
  let J : ℝ := (1+k₁)*M*T/b
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨2*C*(3*ρ+1)+2*J+1,by positivity,?_⟩
  intro d hp2 hq2 z hz i x hx hxΩ L δ U V r sol eU eV
  have hp : 0 < d.p := by linarith [d.hp]
  have hκ : 0 < d.κ := hk₀.trans_le d.hκ.1
  have hq : 0 < d.κ*d.p := by positivity
  have hlow : lam ≤ concentrationRate d.κ := (concentrationRate_compact_bounds hk₀ d.hκ).2.1
  have hLam : 0 ≤ concentrationRate d.κ := (hlam.trans_le hlow).le
  have hbAB := (uniform_compact_amplitude_lower k₀ k₁ H hk₀ hk hH).2
    d.p d.κ (concentrationRate d.κ) (d.z i).1 hp2 hq2 d.hκ hLam (d.hz i).1
  have hbU : b ≤ U := hbAB.1
  have hbV : b ≤ V := hbAB.2
  have hU : 0 < U := hb0.trans_le hbU
  have hV : 0 < V := hb0.trans_le hbV
  let ε : ℝ := Real.exp (-(d.p*concentrationRate d.κ))
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.le hLam))
  have hεm : ε^(m-2) ≤ 1 := Real.rpow_le_one hε.le hε1 (by linarith)
  have hsmall : ε^η ≤ T/d.p := exponential_power_inverse_bound hp hlam hlow hη
  have hhu : |closedDatumExtension z.1 x| ≤ M*T/d.p := by
    rw [closedDatumExtension_apply _ x (subset_closure hxΩ)]
    exact (((z.1.norm_coe_le_norm _).trans (norm_fst_le z)).trans hz).trans
      ((mul_le_mul_of_nonneg_left hsmall hM.le).trans_eq (by ring))
  have hhv : |closedDatumExtension z.2 x| ≤ M*T/d.p := by
    rw [closedDatumExtension_apply _ x (subset_closure hxΩ)]
    exact (((z.2.norm_coe_le_norm _).trans (norm_snd_le z)).trans hz).trans
      ((mul_le_mul_of_nonneg_left hsmall hM.le).trans_eq (by ring))
  have hcu : |(d.κ*d.p/U)*closedDatumExtension z.1 x| ≤ J := by
    rw [abs_mul,abs_of_pos (div_pos hq hU)]
    calc
      _ ≤ (d.κ*d.p/U)*(M*T/d.p) := mul_le_mul_of_nonneg_left hhu (by positivity)
      _ = d.κ*M*T/U := by field_simp
      _ ≤ d.κ*M*T/b := div_le_div_of_nonneg_left (by positivity) hb0 hbU
      _ ≤ J := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [d.hκ.2] : d.κ ≤ 1+k₁) hM.le) hT.le) hb0.le
  have hcv : |(d.p/V)*closedDatumExtension z.2 x| ≤ J := by
    rw [abs_mul,abs_of_pos (div_pos hp hV)]
    calc
      _ ≤ (d.p/V)*(M*T/d.p) := mul_le_mul_of_nonneg_left hhv (by positivity)
      _ = M*T/V := by field_simp
      _ ≤ M*T/b := div_le_div_of_nonneg_left (by positivity) hb0 hbV
      _ ≤ J := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hk₁.le (mul_pos hM hT).le]) hb0.le
  have hgeom := hbg d.p d.κ hp2 hq2 d.hκ d.hp d.hq d.ξ d.z d.RU d.RV i
    (d.hz i).1 x (m-2) (d.herr i x hx) (d.hrem i x hx)
  have hdist : ‖x-d.ξ i‖ ≤ 3*ρ := (show ‖x-d.ξ i‖ < 3*ρ by simpa only [mem_ball,dist_eq_norm] using hx).le
  have hB : C*(‖x-d.ξ i‖+ε^(m-2)) ≤ C*(3*ρ+1) :=
    mul_le_mul_of_nonneg_left (add_le_add hdist hεm) hC.le
  have hnorm : |eU|+|eV| ≤ 2*C*(3*ρ+1)+2*J+1 := by
    have hu := abs_add_le
      (actualNormalizedU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x)
      ((d.κ*d.p/U)*closedDatumExtension z.1 x)
    have hv := abs_add_le
      (actualNormalizedV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x)
      ((d.p/V)*closedDatumExtension z.2 x)
    change |eU| ≤ _ at hu
    change |eV| ≤ _ at hv
    dsimp only [ε] at hB
    linarith [hgeom.1,hgeom.2]
  have hf := actual_normalized_formulas hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV d.hmatch i x
  change d.sumU x=(U/(d.κ*d.p))*(d.κ*d.p+sol.u r+_) ∧
    d.sumV x=(V/d.p)*(d.p+sol.v r+_) at hf
  refine ⟨hnorm,?_,?_⟩
  · rw [hf.1]
    dsimp only [eU]
    field_simp
    ring
  · rw [hf.2]
    dsimp only [eV]
    field_simp
    ring

end PlanarArxiv.Construction
