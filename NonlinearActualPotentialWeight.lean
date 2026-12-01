import LinearActualLinearBackground
import LinearActualRescaledPotential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem potentialBubbleTail_le_scaledBubbleWeight {m σ δ:ℝ}
    (hm:2+σ ≤ m) (hδ:0 < δ) (ξ x:E) :
    potentialBubbleTail m δ ξ x ≤ scaledBubbleWeight σ δ ξ x := by
  have hb:1 ≤ 1+‖x-ξ‖/δ:=le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hδ.le)
  have hh:=Real.rpow_le_rpow_of_exponent_le hb (show -m ≤ -(2+σ) by linarith)
  have he:scaledBubbleWeight σ δ ξ x=(1/δ^2)*(1+‖x-ξ‖/δ)^(-(2+σ)):=by
    rw [Real.rpow_neg (by positivity : 0 ≤ 1+‖x-ξ‖/δ)]
    dsimp [scaledBubbleWeight]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- The genuine projected potentials are uniformly dominated by the literal
residual weight. The exterior remainder is proved small, not supplied as a
new pointwise hypothesis. Constants precede every actual background. -/
theorem actual_background_potential_weight {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr σ:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hmσ:2+σ ≤ m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,Metric.ball (ξ i) (4*ρ)⊆Ω) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀x∈Ω,0 ≤ d.potentialU x ∧ 0 ≤ d.potentialV x ∧
        d.potentialU x+d.potentialV x ≤ C*residualWeight σ
          (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ x := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hmain⟩:=uniform_actual_global_potential
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr
  obtain ⟨P₁,_hP₁,htail⟩:=uniform_actual_exterior_remainder (M:=0)
    hΩ hb hgraph hJ hk₀ hk hm hρ hH (by norm_num) hK hinside
  refine ⟨max P₀ P₁,C₀+1,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro d hd x hx
  have hpot:=((hmain d.p d.κ ((le_max_left _ _).trans hd) d.hκ).2.2
    d.hp d.hq d.ξ d.z d.hz d.RU d.RV d.hspec d.hmatch d.herr d.hrem x hx)
  have ht:=((htail d.p d.κ ((le_max_right _ _).trans hd) d.hκ).2.2
    d.hp d.hq d.ξ d.hξ d.z d.RU d.RV d.hz d.hspec).2.2.2 x
  have hext:projectedExteriorRemainder hΩ hb hgraph d.p d.κ ρ d.hp d.hq d.ξ d.z d.RU d.RV x ≤ 1:=by
    have hh:=ht.2.1
    simp only [Real.rpow_zero,one_mul] at hh
    exact hh.trans (Real.exp_le_one_iff.mpr (by linarith [d.hp]))
  let δ:=fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))
  have hsum:∑j,potentialBubbleTail m (δ j) (d.ξ j) x ≤
      ∑j,scaledBubbleWeight σ (δ j) (d.ξ j) x:=
    Finset.sum_le_sum (fun j _=>potentialBubbleTail_le_scaledBubbleWeight hmσ (Real.exp_pos _) _ _)
  have hnon:=actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec x (subset_closure hx)
  refine ⟨mul_nonneg (by linarith [d.hp]) (Real.rpow_nonneg hnon.2.1 _),
    mul_nonneg (by linarith [d.hq]) (Real.rpow_nonneg hnon.1 _),?_⟩
  have hsn:0 ≤ ∑j,scaledBubbleWeight σ (δ j) (d.ξ j) x:=
    Finset.sum_nonneg (fun j _=>(scaledBubbleWeight_pos σ (Real.exp_pos _) _ _).le)
  have hh:=mul_le_mul_of_nonneg_left hsum hC₀.le
  change d.potentialU x+d.potentialV x ≤ (C₀+1)*(1+∑j,scaledBubbleWeight σ (δ j) (d.ξ j) x)
  change d.potentialU x+d.potentialV x ≤ C₀*(∑j,potentialBubbleTail m (δ j) (d.ξ j) x)+_ at hpot
  nlinarith

end RadialPower.NonlinearFixedPoint
