import PaperMorseMultiplierLimit
import PaperMorseForceHessianLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology NNReal ContDiff BoundedContinuousFunction
namespace PlanarArxiv.Construction
open BoundaryGeometry.HolderGeometry PlanarPDE.NormalizedBoundary RadialPower
open RadialPower.ReducedEquations RadialPower.ProjectionCell RadialPower.Geometric
open RadialPower.Matching RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For every fixed displacement of the original centres, the rescaled
ordinary multiplier derivative converges to the actual interaction Hessian. -/
theorem actual_multiplier_derivative_limit {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x) (hα:0<α) (hα₁:α<1)
    {k₀ k₁ ρ H Cg m η M C l u:ℝ} {K:Set (Fin N→E)} {χ:ℝ→ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hH:0≤H) (hρ:0<ρ) (hCg:0≤Cg) (hm:2 < m) (hη:0<η) (hM:0≤M)
    (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hχ01:∀s,χ s∈Icc (0:ℝ) 1)
    (hcut:∀s,2*ρ ≤ s → χ s=0) (hi:∀y∈K,∀i,ball (y i) (4*ρ)⊆Ω)
    (hsep:∀y∈K,∀i j,i≠j→Disjoint (ball (y i) (4*ρ)) (ball (y j) (4*ρ)))
    (p:ℕ→ℝ) (hp:Tendsto p atTop atTop)
    (A:∀n,ActualC1ReducedFamily ho hb hg k₀ k₁ ρ H Cg m η M C (p n) χ K)
    (G:ℕ→(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (B:∀n,NondegenerateActualFamily (A n) (G n) hχ)
    (κ:Icc k₀ k₁) (ξ:ℕ→K) (hin:∀n,(ξ n:Fin N→E)∈interior K)
    (hc:∀n,((A n).a (κ,ξ n)).c=0) {q:Fin N→E} (hξ:Tendsto (fun n=>(ξ n:Fin N→E)) atTop (𝓝 q))
    (v:Fin N→E) (i:Fin N) (j:Fin 2):
    let δ:=fun n=>Real.exp (-(p n*concentrationRate κ+(((A n).d (κ,ξ n)).z i).1))
    let prod:=canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ
    Tendsto (fun n=>p n/δ n*(fderiv ℝ ((B n).T κ) (ξ n) v).2 (i,j)) atTop
      (𝓝 ((-prod*(fderiv ℝ (canonicalInteractionGradient ho hb hg) q v i j))/canonicalTranslationGram κ)):=by
  intro δ prod
  have hkκ:0<(κ:ℝ):=hk₀.trans_le κ.property.1
  have hpos:=canonical_outer_coefficients_pos hkκ
  have hχ₁:=hχ.of_le (by norm_num : (1:WithTop ℕ∞)≤2)
  have HF:=((ContinuousLinearMap.apply ℝ (Fin N→E) v).continuous.tendsto _).comp
    (moving_force_hessian_limit A κ ξ hholder hα hα₁ hK hsub hp hξ)
  let HH:=fderiv ℝ (canonicalInteractionGradient ho hb hg) q v
  have HFij (k:Fin 2):Tendsto (fun n=>fderiv ℝ ((A n).ambientForce κ) (ξ n) v i k) atTop (𝓝 (HH i k)):=
    (EuclideanSpace.proj k:E→L[ℝ]ℝ).continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mp HF i)
  obtain ⟨PC,_,hPC⟩:=actual_family_force_gram_continuous (Cg:=Cg) (ρ:=ρ) (η:=η) (M:=M) (C:=C)
    ho hb hg hJ hk₀ hk hH hK hsub hχ₁ hnear
  apply physical_multiplier_scale_limit p δ (fun n l k=>familyForceGram (A n) (κ,ξ n) hχ.continuous i l k)
    (fun n l=>(fderiv ℝ ((B n).T κ) (ξ n) v).2 (i,l)) (fun n k=>fderiv ℝ ((A n).ambientForce κ) (ξ n) v i k)
    (HH i) (mul_ne_zero hpos.1.ne' hpos.2.ne') (canonicalTranslationGram_integrable_negative hkκ).2.ne
    (fun _=>(Real.exp_pos _).ne') _ HFij _ j
  · exact moving_force_gram_limit A κ ξ hk₀ hk hH hρ hCg hm hη hM hχ₁ hnear hχ01 hcut hi hp i
  · filter_upwards [hp.eventually_ge_atTop PC] with n hn k
    exact actual_force_gram_derivative (A n) (B n) κ (ξ n) (hin n) (hc n) hρ hnear hcut hi hsep
      (hPC (p n) hn (A n) κ (ξ n) (hin n)) v i k

end PlanarArxiv.Construction
