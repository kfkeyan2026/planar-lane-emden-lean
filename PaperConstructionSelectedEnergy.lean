import PaperConstructionSelectedEnergyMeasures

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric MeasureTheory RadialShooting InnerProductSpace
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Energy conclusions for one selected actual family on its original domain.
The weak limits are tested against all bounded continuous functions, and the
total energies use the actual classical gradients. -/
structure SelectedEnergyLimit {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K) (ξstar : Fin N → E) : Prop where
  exact_energy : ∀ p hp κ,
    let U := (A p hp).correctedU (κ,Ξ p hp κ)
    let V := (A p hp).correctedV (κ,Ξ p hp κ)
    IntegrableOn (fun x => V x^(p+1)) Ω ∧
    IntegrableOn (fun x => U x^((κ : ℝ)*p+1)) Ω ∧
    IntegrableOn (fun x => ⟪DeGiorgi.smoothGradField U x,DeGiorgi.smoothGradField V x⟫_ℝ) Ω ∧
    p*(∫ x in Ω,⟪DeGiorgi.smoothGradField U x,DeGiorgi.smoothGradField V x⟫_ℝ)=p*(∫ x in Ω,V x^(p+1)) ∧
    p*(∫ x in Ω,V x^(p+1))=p*(∫ x in Ω,U x^((κ : ℝ)*p+1))
  energy_measures : ∀ (p : ℕ → ℝ) (hp : ∀ n,P≤p n),Tendsto p atTop atTop →
    ∀ (κ : ℕ → Icc k₀ k₁) (κ₀ : ℝ),Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀) → 0<κ₀ →
    ∀ φ : E →ᵇ ℝ,
    let U := fun n => (A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n))
    let V := fun n => (A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n))
    Tendsto (fun n => p n*(∫ x in Ω,φ x*(V n x)^(p n+1))) atTop
      (𝓝 (2*Real.pi*Real.exp 1*radialB κ₀*(∑ i,φ (ξstar i)))) ∧
    Tendsto (fun n => p n*(∫ x in Ω,φ x*(U n x)^((κ n : ℝ)*p n+1))) atTop
      (𝓝 (2*Real.pi*Real.exp 1*radialB κ₀*(∑ i,φ (ξstar i))))
  energy_total : ∀ (p : ℕ → ℝ) (hp : ∀ n,P≤p n),Tendsto p atTop atTop →
    ∀ (κ : ℕ → Icc k₀ k₁) (κ₀ : ℝ),Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀) → 0<κ₀ →
    let U := fun n => (A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n))
    let V := fun n => (A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n))
    Tendsto (fun n => p n*(∫ x in Ω,⟪DeGiorgi.smoothGradField (U n) x,DeGiorgi.smoothGradField (V n) x⟫_ℝ))
      atTop (𝓝 (2*Real.pi*Real.exp 1*(N : ℝ)*radialB κ₀)) ∧
    Tendsto (fun n => p n*(∫ x in Ω,(V n x)^(p n+1))) atTop
      (𝓝 (2*Real.pi*Real.exp 1*(N : ℝ)*radialB κ₀)) ∧
    Tendsto (fun n => p n*(∫ x in Ω,(U n x)^((κ n : ℝ)*p n+1))) atTop
      (𝓝 (2*Real.pi*Real.exp 1*(N : ℝ)*radialB κ₀))

/-- The same selected zero-force family satisfies the complete original
energy conclusions. The center convergence is the actual uniform selection. -/
theorem actual_selected_energy_limit {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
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
    (hcz : ∀ p hp κ j,(A p hp).c (κ,Ξ p hp κ) j=0) : SelectedEnergyLimit A Ξ ξstar := by
  have hexact := fun p hp κ => actual_family_zero_multiplier_cross_energy
    (A p hp) hχ hnear (κ,Ξ p hp κ) (hcz p hp κ)
  have hmeasure : ∀ (p : ℕ → ℝ) (hp : ∀ n,P≤p n),Tendsto p atTop atTop →
      ∀ (κ : ℕ → Icc k₀ k₁) (κ₀ : ℝ),Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀) → 0<κ₀ →
      ∀ φ : E →ᵇ ℝ,
      Tendsto (fun n => p n*(∫ x in Ω,φ x*((A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n)) x)^(p n+1)))
        atTop (𝓝 (2*Real.pi*Real.exp 1*radialB κ₀*(∑ i,φ (ξstar i)))) ∧
      Tendsto (fun n => p n*(∫ x in Ω,φ x*((A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n)) x)^((κ n : ℝ)*p n+1)))
        atTop (𝓝 (2*Real.pi*Real.exp 1*radialB κ₀*(∑ i,φ (ξstar i)))) := by
    intro p hp hpl κ κ₀ hκ hκ₀ φ
    have hξ (i : Fin N) : Tendsto (fun n => (Ξ (p n) (hp n) (κ n) : Fin N → E) i) atTop (𝓝 (ξstar i)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨Q,_hPQ,hQ⟩ := hconv ε hε
      filter_upwards [hpl.eventually (eventually_ge_atTop Q)] with n hn
      simpa only [dist_eq_norm,Pi.sub_apply] using
        (norm_le_pi_norm ((Ξ (p n) (hp n) (κ n) : Fin N → E)-ξstar) i).trans_lt
          (hQ (p n) (hp n) hn (κ n))
    exact hinner.path_energy_measures hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hη hM hK hinside hsep
      hχ hnear hp hpl κ hκ hκ₀ hξ (fun n => hcz (p n) (hp n) (κ n)) φ
  refine ⟨hexact,hmeasure,?_⟩
  intro p hp hpl κ κ₀ hκ hκ₀ U V
  have hh := hmeasure p hp hpl κ κ₀ hκ hκ₀ (BoundedContinuousFunction.const E (1 : ℝ))
  have hV : Tendsto (fun n => p n*(∫ x in Ω,(V n x)^(p n+1))) atTop
      (𝓝 (2*Real.pi*Real.exp 1*(N : ℝ)*radialB κ₀)) := by
    simpa [V,mul_comm,mul_left_comm,mul_assoc] using hh.1
  have hU : Tendsto (fun n => p n*(∫ x in Ω,(U n x)^((κ n : ℝ)*p n+1))) atTop
      (𝓝 (2*Real.pi*Real.exp 1*(N : ℝ)*radialB κ₀)) := by
    simpa [U,mul_comm,mul_left_comm,mul_assoc] using hh.2
  refine ⟨?_,hV,hU⟩
  apply hV.congr' (Eventually.of_forall fun n => ?_)
  exact (hexact (p n) (hp n) (κ n)).2.2.2.1.symm

end PlanarArxiv.Construction
