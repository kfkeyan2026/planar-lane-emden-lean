import EndpointSourceMeasures

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting InnerProductSpace
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Source weak limits of the same actual selected family. -/
structure SelectedSourceLimit {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K) (ξstar : Fin N → E) : Prop where
  source_measures : ∀ (p : ℕ → ℝ) (hp : ∀ n,P≤p n),Tendsto p atTop atTop →
    ∀ (κ : ℕ → Icc k₀ k₁) (κ₀ : ℝ),Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀) → 0<κ₀ →
    ∀ φ : E →ᵇ ℝ,
    let U := fun n => (A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n))
    let V := fun n => (A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n))
    Tendsto (fun n => p n*(∫ x in Ω,φ x*(V n x)^(p n))) atTop
      (𝓝 (2*Real.pi*Real.exp (1/(1+κ₀))*radialB κ₀*(∑ i,φ (ξstar i)))) ∧
    Tendsto (fun n => p n*(∫ x in Ω,φ x*(U n x)^((κ n : ℝ)*p n))) atTop
      (𝓝 (2*Real.pi*Real.exp (κ₀/(1+κ₀))*radialB κ₀*(∑ i,φ (ξstar i))))

/-- The actual core/source analysis supplies all source limits without a convergence premise. -/
theorem actual_selected_source_limit {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg η M Cc P : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hη : 0<η) (hM : 0<M) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ),χ s=1)
    (A : (p : ℝ) → P≤p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p : ℝ) → P≤p → Icc k₀ k₁ → K) (hinner : SelectedInnerScale A Ξ)
    {ξstar : Fin N → E}
    (hconv : ∀ ε>0,∃ Q : ℝ,P≤Q ∧ ∀ p hp,Q≤p → ∀ κ,‖(Ξ p hp κ : Fin N → E)-ξstar‖<ε)
    (hcz : ∀ p hp κ j,(A p hp).c (κ,Ξ p hp κ) j=0) : SelectedSourceLimit A Ξ ξstar := by
  constructor
  intro p hp hpl κ κ₀ hκ hκ₀ φ
  have hξ (i : Fin N) : Tendsto (fun n => (Ξ (p n) (hp n) (κ n) : Fin N → E) i) atTop (𝓝 (ξstar i)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨Q,_hPQ,hQ⟩ := hconv ε hε
    filter_upwards [hpl.eventually (eventually_ge_atTop Q)] with n hn
    simpa only [dist_eq_norm,Pi.sub_apply] using
      (norm_le_pi_norm ((Ξ (p n) (hp n) (κ n) : Fin N → E)-ξstar) i).trans_lt
        (hQ (p n) (hp n) hn (κ n))
  exact hinner.path_source_measures hJ hk₀ hk hm hρ hH hCg hη hM hK hinside hsep
    hχ hnear hp hpl κ hκ hκ₀ hξ (fun n => hcz (p n) (hp n) (κ n)) φ

end RadialPower.ReducedEquations
