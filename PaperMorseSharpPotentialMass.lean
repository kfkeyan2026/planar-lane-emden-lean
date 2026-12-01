import PaperSharpActualPotentialDifference
import LinearResidualWeightIntegral
import PaperCoreLogBackground

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ProjectedLinear
open RadialPower.ProjectionCell RadialPower.Geometric
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual nonlinear potential perturbation is small in total variation,
uniformly before the background and the correction are selected. -/
theorem uniform_actual_sharp_potential_L1 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hη:0<η) (hM:0<M) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃P C:ℝ,0<P ∧0<C ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ‖z‖≤M*(Real.exp (-(d.p*concentrationRate d.κ)))^η→
      IntegrableOn (fun x=>|d.sharpPotentialU z x-d.potentialU x|+
        |d.sharpPotentialV z x-d.potentialV x|) Ω ∧
      (∫x in Ω,|d.sharpPotentialU z x-d.potentialU x|+
        |d.sharpPotentialV z x-d.potentialV x|)≤
        C*d.p*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
  obtain ⟨P,C,hP,hC,hbound⟩:=actual_sharp_potential_difference hΩ hb hg hholder hα hα1
    hJ hk₀ hk (by linarith) hm hρ hH hCg hCr hη hM hK hinside
  obtain ⟨D,hD,hint⟩:=residualWeight_source_integral_uniform (n:=N) hb hσ
  refine ⟨P,D*C,hP,mul_pos hD hC,?_⟩
  intro d hd z hz
  let f:E→ℝ:=fun x=>|d.sharpPotentialU z x-d.potentialU x|+
    |d.sharpPotentialV z x-d.potentialV x|
  have hfc:ContinuousOn f Ω:=
    (((d.sharpPotentialU_continuous z).sub d.potentials_continuous.1).abs.add
      ((d.sharpPotentialV_continuous z).sub d.potentials_continuous.2).abs).mono subset_closure
  have hfn:∀x,0≤f x:=fun x=>add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hi:=hint (fun i=>d.cellScale i) d.ξ (fun i=>d.cellScale_pos i) f
    (C*d.p*(Real.exp (-(d.p*concentrationRate d.κ)))^η)
    (mul_nonneg (mul_nonneg hC.le (by linarith [d.hp]))
      (Real.rpow_nonneg (Real.exp_nonneg _) _))
    (hfc.aestronglyMeasurable hΩ.measurableSet) (by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      rw [abs_of_nonneg (hfn x)]
      exact (hbound d hd z hz).1 x hx)
  refine ⟨hi.1,?_⟩
  have habs:(fun x=>|f x|)=f:=funext (fun x=>abs_of_nonneg (hfn x))
  rw [habs] at hi
  simpa only [mul_assoc] using hi.2

/-- Positive compact ratio intervals force the actual exponential error,
even after multiplication by p, to vanish along every unbounded path. -/
theorem concentration_error_times_p_tendsto {k₀ k₁ η:ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hη:0<η)
    (p κ:ℕ→ℝ) (hp:Tendsto p atTop atTop) (hκ:∀n,κ n∈Icc k₀ k₁) :
    Tendsto (fun n=>p n*(Real.exp (-(p n*concentrationRate (κ n))))^η) atTop (𝓝 0) := by
  obtain ⟨P,hP,hsmall⟩:=actual_concentration_contraction_threshold
    (M:=1) (D:=1) (C₀:=1) hk₀ hk hη (by norm_num) (by norm_num) (by norm_num)
  apply squeeze_zero' (f:=fun n=>p n*(Real.exp (-(p n*concentrationRate (κ n))))^η)
    (g:=fun n=>(1/2:ℝ)/p n)
  · filter_upwards [hp.eventually_ge_atTop P] with n hn
    exact mul_nonneg (hP.trans_le hn).le (Real.rpow_nonneg (Real.exp_nonneg _) _)
  · filter_upwards [hp.eventually_ge_atTop P] with n hn
    have hh:=(hsmall (p n) (κ n) hn (hκ n)).2.2
    apply (le_div_iff₀ (hP.trans_le hn)).mpr
    nlinarith only [hh]
  · exact hp.const_div_atTop (1/2)

end PlanarArxiv.Construction
