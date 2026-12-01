import ConstructionSelectedEnergyDensity
import ConstructionCorrectedCoreBounds
import ConstructionMovingCoreIntegral
import ResidualIntegralKernel
import RadialEntirePlaneMass
import LinearMatchedMassLimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem moving_core_decay_integral_tendsto {r m C : ℝ}
    (hr : 0 < r) (hm : 2 < m) (hC : 0 ≤ C)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {ξ : ℕ → E} {ξ₀ : E} (hξ : Tendsto ξ atTop (𝓝 ξ₀))
    {f : ℕ → E → ℝ} (hf : ∀ᶠ n in atTop, ContinuousOn (f n) (ball (ξ n) r))
    (hbound : ∀ᶠ n in atTop, ∀ x ∈ ball (ξ n) r,
      (δ n)^2*|f n x| ≤ C*(1+(δ n)⁻¹*‖x-ξ n‖)^(-m))
    {F : E → ℝ} (hlim : ∀ y, Tendsto (fun n => (δ n)^2*f n (ξ n+δ n•y)) atTop (𝓝 (F y)))
    (φ : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ x in ball (ξ n) r,φ x*f n x) atTop (𝓝 (φ ξ₀*∫ y,F y)) := by
  apply moving_core_weighted_integral_tendsto hr hδ hδlim hξ hf
    ((integrable_decay m hm).const_mul C) _ hlim φ
  filter_upwards [hbound] with n hn
  intro y
  by_cases hx : ξ n+δ n•y ∈ ball (ξ n) r
  · rw [indicator_of_mem hx,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hh := hn _ hx
    have he : (δ n)⁻¹*‖ξ n+δ n•y-ξ n‖=‖y‖ := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hδ n)]
      field_simp [(hδ n).ne']
    simpa only [he] using hh
  · rw [indicator_of_notMem hx,mul_zero,abs_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (by positivity) _)

theorem canonical_energy_density_integrals {κ : ℝ} (hκ : 0 < κ) :
    (∫ y : E,Real.exp 1/κ*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v ‖y‖)) =
      2*Real.pi*Real.exp 1*radialB κ ∧
    (∫ y : E,Real.exp 1*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u ‖y‖)) =
      2*Real.pi*Real.exp 1*radialB κ := by
  constructor
  · rw [integral_const_mul,entire_plane_radial_integral
      (fun r => Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))]
    change Real.exp 1/κ*(2*Real.pi*radialA κ)=_
    rw [(canonical_masses_closed_form hκ).1,(canonical_masses_closed_form hκ).2]
    field_simp
    ring
  · rw [integral_const_mul,entire_plane_radial_integral
      (fun r => Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u r))]
    change Real.exp 1*(2*Real.pi*radialB κ)=_
    ring

/-- Each moving physical core has its canonical energy mass, for the same
selected actual family. All domination is derived from its original data. -/
theorem SelectedInnerScale.path_core_energy
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m l u η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    {A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K}
    {Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K} (h : SelectedInnerScale A Ξ)
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hη : 0 < η) (hM : 0 < M)
    (hinside : ∀ ξ ∈ K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω)
    {p : ℕ → ℝ} (hp : ∀ n,P ≤ p n) (hpl : Tendsto p atTop atTop)
    (κ : ℕ → Icc k₀ k₁) {κ₀ : ℝ} (hκ : Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀))
    (hκ₀ : 0 < κ₀) (i : Fin N) {ξ₀ : E}
    (hξ : Tendsto (fun n => (Ξ (p n) (hp n) (κ n) : Fin N → E) i) atTop (𝓝 ξ₀))
    (φ : E →ᵇ ℝ) :
    let a := fun n => A (p n) (hp n)
    let t := fun n => (κ n,Ξ (p n) (hp n) (κ n))
    let ξ := fun n => (Ξ (p n) (hp n) (κ n) : Fin N → E) i
    Tendsto (fun n => ∫ x in ball (ξ n) (3*ρ),φ x*(p n*(max ((a n).correctedV (t n) x) 0)^(p n+1)))
      atTop (𝓝 (φ ξ₀*(2*Real.pi*Real.exp 1*radialB κ₀))) ∧
    Tendsto (fun n => ∫ x in ball (ξ n) (3*ρ),φ x*(p n*(max ((a n).correctedU (t n) x) 0)^((κ n : ℝ)*p n+1)))
      atTop (𝓝 (φ ξ₀*(2*Real.pi*Real.exp 1*radialB κ₀))) := by
  intro a t ξ
  let δ := fun n => Real.exp (-(p n*concentrationRate (κ n)+(((a n).d (t n)).z i).1))
  let fV := fun n x => p n*(max ((a n).correctedV (t n) x) 0)^(p n+1)
  let fU := fun n x => p n*(max ((a n).correctedU (t n) x) 0)^((κ n : ℝ)*p n+1)
  have hδ : ∀ n,0<δ n := fun _ => Real.exp_pos _
  have hδlim : Tendsto δ atTop (𝓝 0) := (h.path_scales hp hpl κ hκ hκ₀ i).1
  have hin (n : ℕ) : ball (ξ n) (3*ρ) ⊆ Ω :=
    (ball_subset_ball (by linarith : 3*ρ≤4*ρ)).trans
      (hinside _ (Ξ (p n) (hp n) (κ n)).property i)
  have hp1 (n : ℕ) : 1<p n := by simpa only [(a n).hdp] using ((a n).d (t n)).hp
  have hq1 (n : ℕ) : 1<(κ n : ℝ)*p n := by
    simpa only [(a n).hdp,(a n).hdk] using ((a n).d (t n)).hq
  have hcont (n : ℕ) : ContinuousOn (fV n) (ball (ξ n) (3*ρ)) ∧
      ContinuousOn (fU n) (ball (ξ n) (3*ρ)) := by
    have hU : ContinuousOn ((a n).correctedU (t n)) (ball (ξ n) (3*ρ)) :=
      (((a n).d (t n)).sumU_continuous.add ((a n).zC1 (t n)).1.continuousOn).mono
        (fun _ hx => subset_closure (hin n hx))
    have hV : ContinuousOn ((a n).correctedV (t n)) (ball (ξ n) (3*ρ)) :=
      (((a n).d (t n)).sumV_continuous.add ((a n).zC1 (t n)).2.continuousOn).mono
        (fun _ hx => subset_closure (hin n hx))
    exact ⟨(((continuous_id.max continuous_const).comp_continuousOn hV).rpow_const
      (fun _ _ => Or.inr (by linarith [hp1 n]))).const_mul _,
      (((continuous_id.max continuous_const).comp_continuousOn hU).rpow_const
      (fun _ _ => Or.inr (by linarith [hq1 n]))).const_mul _⟩
  obtain ⟨Q,B,C,_hQ,_hB,hC,hbound⟩ := actual_corrected_core_bounds
    (K := K) hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCg hη hM
  have hdom : ∀ᶠ n in atTop,∀ x ∈ ball (ξ n) (3*ρ),
      (δ n)^2*|fV n x|≤C*(1+(δ n)⁻¹*‖x-ξ n‖)^(-m) ∧
      (δ n)^2*|fU n x|≤C*(1+(δ n)⁻¹*‖x-ξ n‖)^(-m) := by
    filter_upwards [hpl.eventually (eventually_ge_atTop Q)] with n hn
    intro x hx
    have hh := (hbound ((a n).d (t n)) (by simpa only [(a n).hdp] using hn)
      ((a n).z (t n)) ((a n).small (t n)) i x
      (by simpa only [(a n).hdx] using hx) (hin n hx)).2.2.2.2
    simp only [(a n).hdp,(a n).hdk,(a n).hdx] at hh
    change (δ n)^2*p n*((max ((a n).correctedV (t n) x) 0)^(p n+1)+
      (max ((a n).correctedU (t n) x) 0)^((κ n : ℝ)*p n+1))≤_ at hh
    have hp0 : 0≤p n := by linarith [hp1 n]
    have hV0 : 0≤fV n x := mul_nonneg hp0 (Real.rpow_nonneg (le_max_right _ _) _)
    have hU0 : 0≤fU n x := mul_nonneg hp0 (Real.rpow_nonneg (le_max_right _ _) _)
    have he : (δ n)^2*(fV n x+fU n x)≤C*(1+(δ n)⁻¹*‖x-ξ n‖)^(-m) := by
      simpa only [fV,fU,mul_add,mul_assoc] using hh
    rw [abs_of_nonneg hV0,abs_of_nonneg hU0]
    exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hU0) (sq_nonneg _)).trans he,
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hV0) (sq_nonneg _)).trans he⟩
  have hV := moving_core_decay_integral_tendsto (by positivity : 0<3*ρ) hm hC.le hδ hδlim hξ
    (Eventually.of_forall fun n => (hcont n).1) (hdom.mono fun _ hn x hx => (hn x hx).1)
    (fun y => by simpa only [fV,mul_assoc] using (h.path_energy_density hp hpl κ hκ hκ₀ i y).1) φ
  have hU := moving_core_decay_integral_tendsto (by positivity : 0<3*ρ) hm hC.le hδ hδlim hξ
    (Eventually.of_forall fun n => (hcont n).2) (hdom.mono fun _ hn x hx => (hn x hx).2)
    (fun y => by simpa only [fU,mul_assoc] using (h.path_energy_density hp hpl κ hκ hκ₀ i y).2) φ
  rw [(canonical_energy_density_integrals hκ₀).1] at hV
  rw [(canonical_energy_density_integrals hκ₀).2] at hU
  exact ⟨hV,hU⟩

end RadialPower.ReducedEquations
