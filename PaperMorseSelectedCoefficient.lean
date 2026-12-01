import PaperConstructionSelectedPathLimits
import PaperMulticoreSourceFirstJets
import BoundedGapSymmetricTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.ProjectionCell
open RadialPower.Matching RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
  {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
  {A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η M Cc p χ K}
  {Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K}

/-- Fixed-ratio normalized profiles converge uniformly on every fixed ball,
for the actual selected fields and their actual matching scales. -/
theorem SelectedInnerScale.fixed_ratio_normalized_uniform (h : SelectedInnerScale A Ξ)
    {p : ℕ → ℝ} (hp : ∀ n, P ≤ p n) (hpt : Tendsto p atTop atTop)
    (κ : Icc k₀ k₁) (i : Fin N) :
    let a := fun n => A (p n) (hp n)
    let L := fun n => p n * concentrationRate κ + (((a n).d (κ,Ξ (p n) (hp n) κ)).z i).1
    let x := fun n y => (Ξ (p n) (hp n) κ : Fin N → E) i + Real.exp (-L n) • y
    let b := globalSolution (massRatioParameter globalSolution κ)
    ∀ R : ℝ,
      TendstoUniformlyOn (fun n y => ((κ:ℝ)*p n)*((a n).correctedU (κ,Ξ (p n) (hp n) κ)
        (x n y)/amplitudeU (p n) ((κ:ℝ)*p n) (L n)-1))
        (fun y => b.u ‖y‖) atTop (closedBall 0 R) ∧
      TendstoUniformlyOn (fun n y => p n*((a n).correctedV (κ,Ξ (p n) (hp n) κ)
        (x n y)/amplitudeV (p n) ((κ:ℝ)*p n) (L n)-1))
        (fun y => b.v ‖y‖) atTop (closedBall 0 R) := by
  intro a L x b R
  obtain ⟨Q,C,_hPQ,_hC,hbound⟩ := h.inner_C2 (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hz : Tendsto (fun n => C/p n) atTop (𝓝 0) := hpt.const_div_atTop C
  have he : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ closedBall (0:E) R,
      |((κ:ℝ)*p n)*((a n).correctedU (κ,Ξ (p n) (hp n) κ) (x n y)/
        amplitudeU (p n) ((κ:ℝ)*p n) (L n)-1)-b.u ‖y‖|+
      |p n*((a n).correctedV (κ,Ξ (p n) (hp n) κ) (x n y)/
        amplitudeV (p n) ((κ:ℝ)*p n) (L n)-1)-b.v ‖y‖| < ε := by
    intro ε hε
    filter_upwards [hpt.eventually_ge_atTop Q,hz.eventually (gt_mem_nhds hε)] with n hn hne y hy
    have hh := (hbound (p n) (hp n) hn κ i).2.2.2 y
      (closedBall_subset_closedBall (le_max_left R 1) hy) 0 (by omega)
    have hh' := hh.trans_lt hne
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hh'
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [he ε hε] with n hn y hy
    simpa only [Real.dist_eq,abs_sub_comm] using
      (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) (hn y hy))
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [he ε hε] with n hn y hy
    simpa only [Real.dist_eq,abs_sub_comm] using
      (lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) (hn y hy))

/-- The exact scalar amplitude balance identifies the physical linearized
coefficient with the derivative of the normalized power source. -/
theorem scalar_scaled_power_identity {p δ B w : ℝ} (hp : 0<p) (hB : 0<B)
    (hw : 0≤w) (hb : δ^2*p*B^p/B=1) :
    δ^2*p*w^(p-1)=(max (1+(p*(w/B-1))/p) 0)^(p-1) := by
  have he : 1+(p*(w/B-1))/p=w/B := by field_simp; ring
  rw [he,max_eq_left (div_nonneg hw hB.le),Real.div_rpow hw hB.le]
  have hpow : B^(p-1)=B^p/B := Real.rpow_sub_one hB.ne' p
  have hbal : δ^2*p*B^(p-1)=1 := by rw [hpow]; simpa only [mul_div_assoc] using hb
  apply (eq_div_iff (Real.rpow_pos_of_pos hB (p-1)).ne').mpr
  calc
    δ^2*p*w^(p-1)*B^(p-1)=(δ^2*p*B^(p-1))*w^(p-1) := by ring
    _=w^(p-1) := by rw [hbal,one_mul]

/-- On the actual scalar branch the physical linearized potential converges
to the canonical Liouville potential at each actual matching scale. The input
field is identified with the selected field only in the physical domain. -/
theorem SelectedInnerScale.scalar_coefficient_uniform (h : SelectedInnerScale A Ξ)
    {p : ℕ → ℝ} (hp : ∀ n, P ≤ p n) (hpt : Tendsto p atTop atTop)
    (κ : Icc k₀ k₁) (hκ : (κ:ℝ)=1) (i : Fin N)
    (w : ℕ → E → ℝ) (hw : ∀ n x, x∈Ω → 0≤w n x)
    (he : ∀ n, EqOn (w n) ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) Ω) :
    let L := fun n => p n * concentrationRate κ +
      ((((A (p n) (hp n)).d (κ,Ξ (p n) (hp n) κ)).z i).1)
    let δ := fun n => Real.exp (-L n)
    ∀ R : ℝ, TendstoUniformlyOn
      (fun n y => (δ n)^2*p n*(w n ((Ξ (p n) (hp n) κ : Fin N → E) i+δ n • y))^(p n-1))
      (fun y => Real.exp (equalProfile ‖y‖)) atTop (closedBall 0 R) := by
  intro L δ
  let b := globalSolution (massRatioParameter globalSolution κ)
  have hbc : Continuous (fun y:E => b.u ‖y‖) :=
    continuousOn_univ.mp (b.equation_u.continuous.comp continuous_norm.continuousOn
      (fun y _ => norm_nonneg y))
  have hnorm := h.fixed_ratio_normalized_uniform hp hpt κ i
  have hs := Multicore.power_source_derivative_locally_uniform hpt hbc (fun R => (hnorm R).1)
  have hprofile : (fun y:E => Real.exp (b.u ‖y‖)) = fun y => Real.exp (equalProfile ‖y‖) := by
    funext y
    dsimp only [b]
    rw [hκ,RadialPower.BoundedGap.actual_shape_at_one,
      (RadialPower.BoundedGap.actual_symmetric_profile (norm_nonneg y)).1]
  rw [hprofile] at hs
  intro R
  obtain ⟨Q,C,_hPQ,_hC,hmap⟩ := h.inner_C2 (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  apply (hs R).congr
  filter_upwards [hpt.eventually_ge_atTop Q,hpt.eventually_gt_atTop 0] with n hn hpn y hy
  have hy' : y∈ball (0:E) (2*max R 1) :=
    (closedBall_subset_ball (lt_of_le_of_lt (le_max_left R 1)
      (by linarith [le_max_right R (1:ℝ)]))) hy
  have hx := (hmap (p n) (hp n) hn κ i).1 hy'
  change (Ξ (p n) (hp n) κ : Fin N → E) i+δ n • y∈Ω at hx
  have hb0 := (h.exact_scales (p n) (hp n) κ i).2.1
  have hb := (h.exact_scales (p n) (hp n) κ i).2.2.2.1
  change 0<amplitudeU (p n) ((κ:ℝ)*p n) (L n) at hb0
  change (δ n)^2*((κ:ℝ)*p n)*(amplitudeV (p n) ((κ:ℝ)*p n) (L n))^(p n)/amplitudeU (p n) ((κ:ℝ)*p n) (L n)=1 at hb
  rw [hκ,one_mul] at hb0 hb
  have hab : amplitudeV (p n) (p n) (L n)=amplitudeU (p n) (p n) (L n) := rfl
  rw [hab] at hb
  have hh := scalar_scaled_power_identity hpn hb0 (hw n _ hx) hb
  rw [he n hx] at hh
  dsimp only
  rw [he n hx]
  simpa only [L,δ,hκ,one_mul] using hh.symm

end PlanarArxiv.Construction
