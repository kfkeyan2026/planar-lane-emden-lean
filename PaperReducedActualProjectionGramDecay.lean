import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualProjectionGrowth
import PaperReducedActualCorrectionGramDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem shifted_concentration_scale_reciprocal {p lam lam0 ell H : ℝ}
    (hp : 0 < p) (hlam0 : 0 < lam0) (hlam : lam0 ≤ lam) (hell : |ell| ≤ H) :
    Real.exp (-(p*lam+ell)) ≤ (Real.exp H/lam0)/p := by
  have he := exponential_power_inverse_bound hp hlam0 hlam (by norm_num : (0:ℝ)<1)
  simp only [Real.rpow_one,mul_one] at he
  have hell' : Real.exp (-ell) ≤ Real.exp H := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hell).1])
  rw [neg_add,Real.exp_add]
  calc
    _ ≤ ((1/lam0)/p)*Real.exp H := mul_le_mul he hell' (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- The true actual projection contribution to the normalized translation
matrix is O(1/p), uniformly before choosing the background or center. -/
theorem actual_projection_normalized_gram_error_uniform {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) (hρ : 0 < ρ)
    (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hm : 2 < m) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hB : ∀ s,|χ s| ≤ 1) (hcut : ∀ s,2*ρ ≤ s → χ s=0) :
    ∃ P D : ℝ,0 < P ∧ 0 < D ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      (∀ i,ball (d.ξ i) (4*ρ)⊆Ω) → ∀ i:Fin N,∀ l j:Fin 2,
      |(d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*
        (∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*
          coordinatePartial (actualPairProjectionError d i) j x)| ≤ D/d.p := by
  obtain ⟨P,A,B,hP,hA,hBb,hbound⟩ := actual_projection_normalized_gram_error_bound
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (m:=m) (K:=K)
    hk₀ hk hH hρ hCg hCr hχ hnear hB hcut
  let lam0 : ℝ := k₀/(2*(1+k₁))
  have hlam0 : 0 < lam0 := by dsimp only [lam0]; have : 0 < k₁ := hk₀.trans_le hk; positivity
  let D : ℝ := A*(B*Cg*(Real.exp H/lam0)+Cr*(1/(lam0*(m-2))))+1
  have hD : 0 < D := by
    dsimp only [D]
    have : 0 < m-2 := by linarith
    positivity
  refine ⟨P,D,hP,hD,?_⟩
  intro d hdp hinside i l j
  have hp : 0 < d.p := by linarith [d.hp]
  have hlam : lam0 ≤ concentrationRate d.κ := (concentrationRate_compact_bounds hk₀ d.hκ).2.1
  have hs := shifted_concentration_scale_reciprocal hp hlam0 hlam (d.hz i).1
  have he := exponential_power_inverse_bound hp hlam0 hlam (by linarith : 0 < m-2)
  have hh := hbound d hdp hinside i l j
  calc
    _ ≤ A*(B*Cg*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))+
        Cr*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)) := hh
    _ ≤ A*(B*Cg*((Real.exp H/lam0)/d.p)+Cr*((1/(lam0*(m-2)))/d.p)) := by
      gcongr
    _ ≤ D/d.p := by
      dsimp only [D]
      simp only [div_eq_mul_inv]
      nlinarith [inv_pos.mpr hp]

end PlanarArxiv.Construction
