import PaperMorseForceGramContinuity
import PaperUniqueReducedZeroCanonicalC1
import PaperReducedActualGramUniform
import UniqueReducedZeroC1Stability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology NNReal ContDiff
namespace PlanarArxiv.Construction
open BoundaryGeometry.HolderGeometry PlanarPDE.NormalizedBoundary RadialPower
open RadialPower.ReducedEquations RadialPower.ProjectionCell RadialPower.Geometric
open RadialPower.Matching RadialPower.ReducedC1 RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N:ℕ} {Ω:Set E} {ho:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg m η M C:ℝ}
  {K:Set (Fin N→E)} {χ:ℝ→ℝ} {p:ℕ→ℝ}
  (A:∀n,ActualC1ReducedFamily ho hb hg k₀ k₁ ρ H Cg m η M C (p n) χ K)
  (κ:Icc k₀ k₁) (ξ:ℕ→K)

/-- The ordinary derivative of the physical force tends in operator norm
to the interaction Hessian evaluated at the limiting configuration. -/
theorem moving_force_hessian_limit {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα₁:α<1) (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hp:Tendsto p atTop atTop) {q:Fin N→E} (hξ:Tendsto (fun n=>(ξ n:Fin N→E)) atTop (𝓝 q)):
    Tendsto (fun n=>fderiv ℝ ((A n).ambientForce κ) (ξ n)) atTop
      (𝓝 (fderiv ℝ (canonicalInteractionGradient ho hb hg) q)):=by
  let G:=@canonicalInteractionGradient N Ω ho hb hg
  have hreg (x:Fin N→E) (hx:x∈K):ContDiffAt ℝ 1 G x:=
    canonical_configuration_gradient_contDiffAt ho hb hg hholder hα hα₁ (hsub hx)
  have hq:q∈K:=hK.isClosed.mem_of_tendsto hξ (.of_forall fun n=>(ξ n).property)
  have ht:=((hreg q hq).continuousAt_fderiv (by norm_num)).tendsto.comp hξ
  have hbound (n:ℕ):‖fderiv ℝ ((A n).ambientForce κ) (ξ n)-fderiv ℝ G (ξ n)‖≤C*Real.log (p n)/p n:=
    ((configurationC1Error_pointwise hK (fun _ hx=>(A n).ambientForce_contDiffAt κ hx) hreg (ξ n).property).2).trans
      ((A n).ambientForce_configurationC1Error κ)
  have hlim:Tendsto (fun n=>C*Real.log (p n)/p n) atTop (𝓝 0):=by
    have h:=((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul C).comp hp
    simpa only [Function.comp_def,pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using h
  have hdiff:Tendsto (fun n=>fderiv ℝ ((A n).ambientForce κ) (ξ n)-fderiv ℝ G (ξ n)) atTop (𝓝 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) hbound hlim)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hdiff.add ht

theorem moving_force_gram_limit (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H) (hρ:0<ρ)
    (hCg:0≤Cg) (hm:2 < m) (hη:0<η) (hM:0≤M)
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hχ01:∀s,χ s∈Icc (0:ℝ) 1)
    (hcut:∀s,2*ρ ≤ s → χ s=0) (hi:∀y∈K,∀i,ball (y i) (4*ρ)⊆Ω)
    (hp:Tendsto p atTop atTop) (i:Fin N) (l j:Fin 2):
    let d:=fun n=>(A n).d (κ,ξ n)
    Tendsto (fun n=>p n*Real.exp (-(p n*concentrationRate κ+((d n).z i).1))*
      familyForceGram (A n) (κ,ξ n) hχ.continuous i l j) atTop
      (𝓝 (if l=j then canonicalTranslationGram κ else 0)):=by
  intro d
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨P,_,hgram⟩:=actual_nonlinear_gram_uniform_entries (hΩ:=ho) (hb:=hb) (hgraph:=hg)
    (K:=K) hk₀ hk hH hρ hCg hCg hm hη hM hχ hnear hχ01 hcut (half_pos hε)
  filter_upwards [hp.eventually_ge_atTop P] with n hn
  have hbI:∀i,ball ((d n).ξ i) (4*ρ)⊆Ω:=by dsimp [d];rw [(A n).hdx];exact hi _ (ξ n).property
  have hG:=hgram (d n) (by dsimp [d];rwa [(A n).hdp]) hbI ((A n).a _) i l j
  rw [←familyForceGram_normalized (A n) (κ,ξ n) hχ.continuous hρ hcut hbI] at hG
  dsimp only [d] at hG ⊢
  rw [(A n).hdp,(A n).hdk] at hG
  exact hG.trans_lt (half_lt_self hε)

end PlanarArxiv.Construction
