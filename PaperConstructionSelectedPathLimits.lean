import PaperCentersSelectedInnerScale
import LinearMatchingParameterLimits
import RadialShootingParameterEstimates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
  {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
  {A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K}
  {Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K}

/-- Along any parameter path in one selected family, its actual scales and
amplitudes have the canonical limits. -/
theorem SelectedInnerScale.path_scales (h : SelectedInnerScale A Ξ)
    {p : ℕ → ℝ} (hp : ∀ n, P ≤ p n) (hpl : Tendsto p atTop atTop)
    (κ : ℕ → Icc k₀ k₁) {κ₀ : ℝ} (hκ : Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀))
    (hκ₀ : 0 < κ₀) (i : Fin N) :
    let L := fun n => p n * concentrationRate (κ n) +
      ((((A (p n) (hp n)).d (κ n,Ξ (p n) (hp n) (κ n))).z i).1)
    Tendsto (fun n => Real.exp (-L n)) atTop (𝓝 0) ∧
    Tendsto (fun n => amplitudeU (p n) ((κ n : ℝ)*p n) (L n)) atTop
      (𝓝 (Real.exp (1/(1+κ₀)))) ∧
    Tendsto (fun n => amplitudeV (p n) ((κ n : ℝ)*p n) (L n)) atTop
      (𝓝 (Real.exp (κ₀/(1+κ₀)))) := by
  intro L
  have hδ := matching_scale_tendsto hpl hκ hκ₀
    (fun n => (((A (p n) (hp n)).d (κ n,Ξ (p n) (hp n) (κ n))).hz i).1)
  refine ⟨hδ,?_⟩
  have hd : 1+κ₀ ≠ 0 := by positivity
  have hca := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add hκ) hd)
  have hcb := Real.continuous_exp.continuousAt.tendsto.comp
    (hκ.div (tendsto_const_nhds.add hκ) hd)
  have he : ∀ ε > 0, ∀ᶠ n in atTop,
      |amplitudeU (p n) ((κ n : ℝ)*p n) (L n)-Real.exp (1/(1+(κ n : ℝ)))|+
      |amplitudeV (p n) ((κ n : ℝ)*p n) (L n)-Real.exp ((κ n : ℝ)/(1+(κ n : ℝ)))| < ε := by
    intro ε hε
    obtain ⟨Q,_hPQ,hbnd⟩ := h.amplitude_limit ε hε
    filter_upwards [hpl.eventually (eventually_ge_atTop Q)] with n hn
    exact hbnd (p n) (hp n) hn (κ n) i
  constructor
  · have heA : Tendsto (fun n => amplitudeU (p n) ((κ n : ℝ)*p n) (L n)-
        Real.exp (1/(1+(κ n : ℝ)))) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [he ε hε] with n hn
      simpa only [Real.dist_eq,sub_zero] using
        (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hn)
    simpa only [Function.comp_def,Pi.div_apply,sub_add_cancel,zero_add] using heA.add hca
  · have heB : Tendsto (fun n => amplitudeV (p n) ((κ n : ℝ)*p n) (L n)-
        Real.exp ((κ n : ℝ)/(1+(κ n : ℝ)))) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [he ε hε] with n hn
      simpa only [Real.dist_eq,sub_zero] using
        (lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hn)
    simpa only [Function.comp_def,Pi.div_apply,sub_add_cancel,zero_add] using heB.add hcb

/-- Actual normalized values converge pointwise along every selected parameter
path. The same centers, amplitudes and correction are retained. -/
theorem SelectedInnerScale.path_normalized_values (h : SelectedInnerScale A Ξ)
    {p : ℕ → ℝ} (hp : ∀ n, P ≤ p n) (hpl : Tendsto p atTop atTop)
    (κ : ℕ → Icc k₀ k₁) {κ₀ : ℝ} (hκ : Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀))
    (hκ₀ : 0 < κ₀) (i : Fin N) (y : E) :
    let a := fun n => A (p n) (hp n)
    let L := fun n => p n * concentrationRate (κ n) +
      (((a n).d (κ n,Ξ (p n) (hp n) (κ n))).z i).1
    let x := fun n => (Ξ (p n) (hp n) (κ n) : Fin N → E) i + Real.exp (-L n) • y
    let b := globalSolution (massRatioParameter globalSolution κ₀)
    Tendsto (fun n => ((κ n : ℝ)*p n)*((a n).correctedU (κ n,Ξ (p n) (hp n) (κ n)) (x n)/
      amplitudeU (p n) ((κ n : ℝ)*p n) (L n)-1)) atTop (𝓝 (b.u ‖y‖)) ∧
    Tendsto (fun n => p n*((a n).correctedV (κ n,Ξ (p n) (hp n) (κ n)) (x n)/
      amplitudeV (p n) ((κ n : ℝ)*p n) (L n)-1)) atTop (𝓝 (b.v ‖y‖)) := by
  intro a L x b
  let u := fun n => ((κ n : ℝ)*p n)*((a n).correctedU (κ n,Ξ (p n) (hp n) (κ n)) (x n)/
    amplitudeU (p n) ((κ n : ℝ)*p n) (L n)-1)
  let v := fun n => p n*((a n).correctedV (κ n,Ξ (p n) (hp n) (κ n)) (x n)/
    amplitudeV (p n) ((κ n : ℝ)*p n) (L n)-1)
  let bu := fun n => (globalSolution (massRatioParameter globalSolution (κ n))).u ‖y‖
  let bv := fun n => (globalSolution (massRatioParameter globalSolution (κ n))).v ‖y‖
  have hs := (massRatioParameter_continuousAt globalSolution hκ₀).tendsto.comp hκ
  have hbu : Tendsto bu atTop (𝓝 (b.u ‖y‖)) :=
    ((solution_family_continuous globalSolution (norm_nonneg y)).1.tendsto _).comp hs
  have hbv : Tendsto bv atTop (𝓝 (b.v ‖y‖)) :=
    ((solution_family_continuous globalSolution (norm_nonneg y)).2.tendsto _).comp hs
  obtain ⟨Q,C,_hPQ,_hC,hbnd⟩ := h.inner_C2 (‖y‖+1) (by positivity)
  have hy : y ∈ closedBall (0 : E) (‖y‖+1) := by simp only [mem_closedBall,dist_zero_right]; linarith
  have herr : ∀ᶠ n in atTop, |u n-bu n|+|v n-bv n| ≤ C/p n := by
    filter_upwards [hpl.eventually (eventually_ge_atTop Q)] with n hn
    have hh := (hbnd (p n) (hp n) hn (κ n) i).2.2.2 y hy 0 (by omega)
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hh
  have hzero : Tendsto (fun n => C/p n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp hpl).const_mul C
  have heU : Tendsto (fun n => u n-bu n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g := fun n => C/p n) (Eventually.of_forall (fun n => norm_nonneg _)) _ hzero
    filter_upwards [herr] with n hn
    exact (show ‖u n-bu n‖ ≤ |u n-bu n|+|v n-bv n| by rw [Real.norm_eq_abs]; exact le_add_of_nonneg_right (abs_nonneg _)).trans hn
  have heV : Tendsto (fun n => v n-bv n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g := fun n => C/p n) (Eventually.of_forall (fun n => norm_nonneg _)) _ hzero
    filter_upwards [herr] with n hn
    exact (show ‖v n-bv n‖ ≤ |u n-bu n|+|v n-bv n| by rw [Real.norm_eq_abs]; exact le_add_of_nonneg_left (abs_nonneg _)).trans hn
  exact ⟨by simpa only [sub_add_cancel,zero_add] using heU.add hbu,
    by simpa only [sub_add_cancel,zero_add] using heV.add hbv⟩

end PlanarArxiv.Construction

