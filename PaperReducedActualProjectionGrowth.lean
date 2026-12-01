import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperNonlinearBackgroundLocalJets
import ProjectionAmplitudeUniform
import ReducedTranslationGrowthIBP
import PaperNonlinearMatchingScale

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
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric Residual ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N → E)}

def actualPairProjectionError (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (i : Fin N) (x : E) : ℝ :=
  d.sumU x+d.sumV x-matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x-
    matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x

theorem actualPairProjectionError_contDiffOn
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (i : Fin N) :
    ContDiffOn ℝ 2 (actualPairProjectionError d i) Ω :=
  (((d.projected_sums_contDiffOn.1.add d.projected_sums_contDiffOn.2).mono subset_closure).sub
    (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).1.contDiffOn).sub
    (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).2.contDiffOn

/-- Actual matching and actual prefactors give a linear-growth bound for
the original sum-minus-own-cell error. No gradient estimate is an input. -/
theorem actual_pair_projection_growth_uniform
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) :
    ∃ P B : ℝ,0 < P ∧ 0 < B ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀ i:Fin N,∀ x∈ball (d.ξ i) (3*ρ),
      |actualPairProjectionError d i x| ≤ (B*Cg/d.p)*‖x-d.ξ i‖+
        Cr*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p := by
  obtain ⟨P,D,B,hP,_hD,hB,hamp⟩ := actual_amplitudes_uniform_prefactors hk₀ hk (by norm_num : (0:ℝ)≤1) hH
  refine ⟨P,B,hP,hB,?_⟩
  intro d hdp i x hx
  have hp : 0 < d.p := by linarith [d.hp]
  have hκ : 0 < d.κ := hk₀.trans_le d.hκ.1
  have hlam : concentrationRate d.κ ≤ 1 :=
    (concentrationRate_compact_bounds hk₀ d.hκ).2.2.trans (by norm_num)
  obtain ⟨_,_,hAU,hAV,_,_,hU,hV⟩ := hamp d.p d.κ (concentrationRate d.κ) (d.z i).1
    hdp d.hκ hlam (d.hz i).1
  have hprefU : 0 < amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/(d.κ*d.p) :=
    div_pos hAU (mul_pos hκ hp)
  have hprefV : 0 < amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/d.p := div_pos hAV hp
  have he := actual_matched_sum_identity hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV d.hmatch i x
  have heq : actualPairProjectionError d i x=
      (amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/(d.κ*d.p))*
        actualErrorU hΩ hb hgraph d.p d.κ d.ξ d.z i x+
      (amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/d.p)*
        actualErrorV hΩ hb hgraph d.p d.κ d.ξ d.z i x+
      (localRemainderU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x+
        localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x) := by
    dsimp only [actualPairProjectionError,ActualLinearBackground.sumU,ActualLinearBackground.sumV]
    linarith [he.1,he.2]
  rw [heq]
  have hEU := mul_le_mul_of_nonneg_right hU (abs_nonneg (actualErrorU hΩ hb hgraph d.p d.κ d.ξ d.z i x))
  have hEV := mul_le_mul_of_nonneg_right hV (abs_nonneg (actualErrorV hΩ hb hgraph d.p d.κ d.ξ d.z i x))
  have herr := mul_le_mul_of_nonneg_left (d.herr i x hx) (div_pos hB hp).le
  have hrem := d.hrem i x hx
  calc
    _ ≤ |(amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/(d.κ*d.p))*
        actualErrorU hΩ hb hgraph d.p d.κ d.ξ d.z i x|+
      |(amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/d.p)*
        actualErrorV hΩ hb hgraph d.p d.κ d.ξ d.z i x|+
      (|localRemainderU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x|+
        |localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x|) :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_pos hprefU,abs_of_pos hprefV]
      simp only [div_eq_mul_inv] at hEU hEV herr hrem ⊢
      nlinarith

/-- Uniform actual testing of the original projection error. Its two
terms are scale-small and concentration-small after multiplication by pδ. -/
theorem actual_projection_normalized_gram_error_bound
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) (hρ : 0 < ρ)
    (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hB : ∀ s,|χ s| ≤ 1) (hcut : ∀ s,2*ρ ≤ s → χ s=0) :
    ∃ P A B : ℝ,0 < P ∧ 0 < A ∧ 0 < B ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      (∀ i,ball (d.ξ i) (4*ρ)⊆Ω) → ∀ i:Fin N,∀ l j:Fin 2,
      let δ := Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      |(d.p*δ)*(∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*
        coordinatePartial (actualPairProjectionError d i) j x)| ≤
        A*(B*Cg*δ+Cr*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)) := by
  obtain ⟨P₀,B,hP₀,hBb,hgrowth⟩ := actual_pair_projection_growth_uniform
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (ρ:=ρ) (Cg:=Cg) (Cr:=Cr) (m:=m) (K:=K) hk₀ hk hH
  obtain ⟨P₁,hP₁,hscale⟩ := actual_matching_scale_inner_ball
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (H:=H) (Cg:=Cg) (Cr:=Cr) (m:=m) (K:=K) hk₀ hk hρ hρ
  obtain ⟨A,hA,hint⟩ := translation_weight_linear_growth_uniform hρ hχ hnear hB hcut
  refine ⟨max P₀ P₁,A,B,hP₀.trans_le (le_max_left _ _),hA,hBb,?_⟩
  intro d hdp hinside i l j
  let δ := Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
  have hp : 0 < d.p := by linarith [d.hp]
  have hδ : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := by
    have hh := hscale d ((le_max_right _ _).trans hdp) i
    change δ*ρ ≤ ρ at hh
    nlinarith
  have hsub : closedBall (d.ξ i) (3*ρ)⊆Ω :=
    (closedBall_subset_ball (by linarith : 3*ρ < 4*ρ)).trans (hinside i)
  have hw x (hx : x∈closedBall (d.ξ i) (3*ρ)) : ContDiffAt ℝ 1 (actualPairProjectionError d i) x :=
    (((actualPairProjectionError_contDiffOn d i).of_le (by norm_num)) x (hsub hx)).contDiffAt (hΩ.mem_nhds (hsub hx))
  have hh := hint δ hδ hδ1 (d.ξ i) l j (B*Cg/d.p)
    (Cr*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p)
    (by positivity) (by positivity) (actualPairProjectionError d i) hw
    (hgrowth d ((le_max_left _ _).trans hdp) i)
  dsimp only
  rw [abs_mul,abs_of_pos (mul_pos hp hδ)]
  calc
    _ ≤ (d.p*δ)*(A*(B*Cg/d.p+(Cr*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p)/δ)) :=
      mul_le_mul_of_nonneg_left hh (mul_pos hp hδ).le
    _ = _ := by field_simp [hp.ne',hδ.ne']; ring

end PlanarArxiv.Construction
