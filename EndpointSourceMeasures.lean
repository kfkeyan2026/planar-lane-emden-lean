import EndpointSourceCore
import EndpointSourceExterior
import ConstructionFiniteEnergyPartition
import ConstructionActualCrossEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual source measures on the original domain converge to the finite
sum of canonical point masses. No mass or exterior-smallness premise enters. -/
theorem SelectedInnerScale.path_source_measures
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m l u η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    {A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K}
    {Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K} (h : SelectedInnerScale A Ξ)
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hη : 0 < η) (hM : 0 < M)
    (hK : IsCompact K) (hinside : ∀ ξ ∈ K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K,∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ),χ s=1)
    {p : ℕ → ℝ} (hp : ∀ n,P≤p n) (hpl : Tendsto p atTop atTop)
    (κ : ℕ → Icc k₀ k₁) {κ₀ : ℝ} (hκ : Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀))
    (hκ₀ : 0<κ₀) {ξ₀ : Fin N → E}
    (hξ : ∀ i,Tendsto (fun n => (Ξ (p n) (hp n) (κ n) : Fin N → E) i) atTop (𝓝 (ξ₀ i)))
    (hcz : ∀ n j,(A (p n) (hp n)).c (κ n,Ξ (p n) (hp n) (κ n)) j=0)
    (φ : E →ᵇ ℝ) :
    let a := fun n => A (p n) (hp n)
    let t := fun n => (κ n,Ξ (p n) (hp n) (κ n))
    Tendsto (fun n => p n*(∫ x in Ω,φ x*((a n).correctedV (t n) x)^(p n))) atTop
      (𝓝 (2*Real.pi*Real.exp (1/(1+κ₀))*radialB κ₀*(∑ i,φ (ξ₀ i)))) ∧
    Tendsto (fun n => p n*(∫ x in Ω,φ x*((a n).correctedU (t n) x)^((κ n : ℝ)*p n))) atTop
      (𝓝 (2*Real.pi*Real.exp (κ₀/(1+κ₀))*radialB κ₀*(∑ i,φ (ξ₀ i)))) := by
  intro a t
  let ξ := fun n => (Ξ (p n) (hp n) (κ n) : Fin N → E)
  let S := fun n i => ball (ξ n i) (3*ρ)
  let fV := fun n x => φ x*(p n*((a n).correctedV (t n) x)^(p n))
  let fU := fun n x => φ x*(p n*((a n).correctedU (t n) x)^((κ n : ℝ)*p n))
  have hin (n : ℕ) (i : Fin N) : S n i ⊆ Ω :=
    (ball_subset_ball (by linarith : 3*ρ≤4*ρ)).trans
      (hinside _ (Ξ (p n) (hp n) (κ n)).property i)
  have hdisj (n : ℕ) : Pairwise (fun i j => Disjoint (S n i) (S n j)) := by
    intro i j hij
    exact (hsep _ (Ξ (p n) (hp n) (κ n)).property i j hij).mono
      (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))
  have hp0 (n : ℕ) : 0<p n := by
    have hh := ((a n).d (t n)).hp
    rw [(a n).hdp] at hh
    linarith
  have hnn (n : ℕ) (x : E) (hx : x∈Ω) :
      0≤(a n).correctedU (t n) x ∧ 0≤(a n).correctedV (t n) x :=
    ((a n).zero_multiplier_original_pde hχ hnear (t n) (hcz n)).2.2.1 x (subset_closure hx)
  have hfi (n : ℕ) : IntegrableOn (fV n) Ω ∧ IntegrableOn (fU n) Ω := by
    have hU:ContinuousOn ((a n).correctedU (t n)) (closure Ω):=
      ((a n).d (t n)).sumU_continuous.add ((a n).zC1 (t n)).1.continuousOn
    have hV:ContinuousOn ((a n).correctedV (t n)) (closure Ω):=
      ((a n).d (t n)).sumV_continuous.add ((a n).zC1 (t n)).2.continuousOn
    have hq:0<(κ n:ℝ)*p n:=by
      have hh:=((a n).d (t n)).hq
      rw [(a n).hdp,(a n).hdk] at hh
      linarith
    have hu:=hU.rpow_const (fun _ _=>Or.inr hq.le)
    have hv:=hV.rpow_const (fun _ _=>Or.inr (hp0 n).le)
    exact ⟨((φ.continuous.continuousOn.mul (hv.const_mul (p n))).integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure,
      ((φ.continuous.continuousOn.mul (hu.const_mul (p n))).integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure⟩
  have hcores (i : Fin N) :
      Tendsto (fun n => ∫ x in S n i,fV n x) atTop (𝓝 (φ (ξ₀ i)*(2*Real.pi*Real.exp (1/(1+κ₀))*radialB κ₀))) ∧
      Tendsto (fun n => ∫ x in S n i,fU n x) atTop (𝓝 (φ (ξ₀ i)*(2*Real.pi*Real.exp (κ₀/(1+κ₀))*radialB κ₀))) := by
    have hh := h.path_core_source hJ hk₀ hk hm hρ hH hCg hη hM hinside hp hpl κ hκ hκ₀ i (hξ i) φ
    constructor
    · apply hh.1.congr' (Eventually.of_forall fun n => ?_)
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      change φ x*(p n*(max ((a n).correctedV (t n) x) 0)^(p n))=
        φ x*(p n*((a n).correctedV (t n) x)^(p n))
      rw [max_eq_left (hnn n x (hin n i hx)).2]
    · apply hh.2.congr' (Eventually.of_forall fun n => ?_)
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      change φ x*(p n*(max ((a n).correctedU (t n) x) 0)^((κ n : ℝ)*p n))=
        φ x*(p n*((a n).correctedU (t n) x)^((κ n : ℝ)*p n))
      rw [max_eq_left (hnn n x (hin n i hx)).1]
  obtain ⟨Q,C,_hQ,hC,hbnd⟩ := actual_corrected_exterior_source_bound
    (Cg := Cg) (Cr := Cg) hΩ hb hgraph hJ hk₀ hk hm hρ hH hK hinside hη hM
    (by positivity : 0<3*ρ)
  have hsmall : ∀ᶠ n in atTop,∀ x∈Ω \ (⋃ i,S n i),
      |fV n x|≤‖φ‖*C/p n ∧ |fU n x|≤‖φ‖*C/p n := by
    filter_upwards [hpl.eventually (eventually_ge_atTop Q)] with n hn
    intro x hx
    have hfar (i : Fin N) : 3*ρ≤‖x-((a n).d (t n)).ξ i‖ := by
      have hh : x∉S n i := fun hm => hx.2 (mem_iUnion.mpr ⟨i,hm⟩)
      simpa only [S,mem_ball,not_lt,dist_eq_norm,(a n).hdx] using hh
    have he := hbnd ((a n).d (t n)) (by simpa only [(a n).hdp] using hn)
      ((a n).z (t n)) ((a n).small (t n)) x (subset_closure hx.1) hfar
    simp only [(a n).hdp,(a n).hdk] at he
    change p n*((max ((a n).correctedV (t n) x) 0)^(p n)+
      (max ((a n).correctedU (t n) x) 0)^((κ n : ℝ)*p n))≤C/p n at he
    rw [max_eq_left (hnn n x hx.1).1,max_eq_left (hnn n x hx.1).2] at he
    have hV0 : 0≤p n*((a n).correctedV (t n) x)^(p n) :=
      mul_nonneg (hp0 n).le (Real.rpow_nonneg (hnn n x hx.1).2 _)
    have hU0 : 0≤p n*((a n).correctedU (t n) x)^((κ n : ℝ)*p n) :=
      mul_nonneg (hp0 n).le (Real.rpow_nonneg (hnn n x hx.1).1 _)
    rw [mul_add] at he
    have hV := (le_add_of_nonneg_right hU0).trans he
    have hU := (le_add_of_nonneg_left hV0).trans he
    constructor
    · dsimp only [fV]
      rw [abs_mul,abs_of_nonneg hV0]
      exact (mul_le_mul (φ.norm_coe_le_norm x) hV hV0 (norm_nonneg φ)).trans_eq (by ring)
    · dsimp only [fU]
      rw [abs_mul,abs_of_nonneg hU0]
      exact (mul_le_mul (φ.norm_coe_le_norm x) hU hU0 (norm_nonneg φ)).trans_eq (by ring)
  have hz : Tendsto (fun n => ‖φ‖*C/p n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp hpl).const_mul (‖φ‖*C)
  have hb0 : ∀ n,0≤‖φ‖*C/p n := fun n => div_nonneg (mul_nonneg (norm_nonneg _) hC.le) (hp0 n).le
  have hV := finite_moving_core_integral_tendsto hΩ.measurableSet hb.measure_lt_top S
    (fun _ _ => measurableSet_ball) hin hdisj (Eventually.of_forall fun n => (hfi n).1)
    hb0 hz (hsmall.mono fun _ hn x hx => (hn x hx).1) (fun i => (hcores i).1)
  have hU := finite_moving_core_integral_tendsto hΩ.measurableSet hb.measure_lt_top S
    (fun _ _ => measurableSet_ball) hin hdisj (Eventually.of_forall fun n => (hfi n).2)
    hb0 hz (hsmall.mono fun _ hn x hx => (hn x hx).2) (fun i => (hcores i).2)
  have heqV (n : ℕ) : (∫ x in Ω,fV n x)=p n*(∫ x in Ω,φ x*((a n).correctedV (t n) x)^(p n)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [fV]
    ring
  have heqU (n : ℕ) : (∫ x in Ω,fU n x)=p n*(∫ x in Ω,φ x*((a n).correctedU (t n) x)^((κ n : ℝ)*p n)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [fU]
    ring
  have hsumV : (∑ i,φ (ξ₀ i)*(2*Real.pi*Real.exp (1/(1+κ₀))*radialB κ₀))=
      2*Real.pi*Real.exp (1/(1+κ₀))*radialB κ₀*(∑ i,φ (ξ₀ i)) := by
    rw [←Finset.sum_mul]; ring
  have hsumU : (∑ i,φ (ξ₀ i)*(2*Real.pi*Real.exp (κ₀/(1+κ₀))*radialB κ₀))=
      2*Real.pi*Real.exp (κ₀/(1+κ₀))*radialB κ₀*(∑ i,φ (ξ₀ i)) := by
    rw [←Finset.sum_mul]; ring
  rw [hsumV] at hV
  rw [hsumU] at hU
  exact ⟨hV.congr' (Eventually.of_forall heqV),hU.congr' (Eventually.of_forall heqU)⟩

end RadialPower.ReducedEquations
