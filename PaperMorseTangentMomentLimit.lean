import PaperMorseOrdinaryMomentError
import PaperMorseForceHessianLimit
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Matching ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_ordinary_tangent_moment_limit {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCc:0 < Ccorr)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ ζ:ℝ→ℝ} (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hχcut:∀s,2*ρ ≤ s→χ s=0)
    (hζ:ContDiff ℝ ∞ ζ) (hζabs:∀s≥0,|ζ s| ≤ 1)
    (hone:∀s,0 ≤ s→s ≤ 13*ρ/4→ζ s=1) (hcut:∀s,7*ρ/2 ≤ s→ζ s=0)
    (p:ℕ→ℝ) (hpt:Tendsto p atTop atTop)
    (A:∀n,ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C (p n) χ K)
    (G:ℕ→(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ))
    (B:∀n,NondegenerateActualFamily (A n) (G n) hχ)
    (κ:Icc k₀ k₁) (ξ:ℕ→K) (hin:∀n,(ξ n:Fin N→E)∈interior K)
    (ν μ:Fin N×Fin 2):
    let d:=fun n=>(A n).d (κ,ξ n)
    let t:=fun n=>fderiv ℝ ((B n).T κ) (ξ n) (configurationCoordinateDirection ν.1 ν.2)
    let δ:=fun n=>Real.exp (-(p n*concentrationRate κ+((d n).z μ.1).1))
    Tendsto (fun n=>(p n*δ n)*(∫x in Ω,(d n).testingWeight χ μ x*
      (closedDatumExtension (t n).1.1 x+closedDatumExtension (t n).1.2 x))) atTop
      (𝓝 (-(if ν=μ then canonicalTranslationGram κ else 0))) := by
  classical
  intro d t δ
  obtain ⟨P,Cb,_,hCb,hbnd⟩:=actual_ordinary_tangent_moment_error hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCc hK hsub hinside hsep hσ hσ2 hη hη1 hηm
    hχ01 hχ hnear hχone hχcut hζ hζabs hone hcut
  let M:=fun n=>(p n*δ n)*(∫x in Ω,(d n).testingWeight χ μ x*
    (closedDatumExtension (t n).1.1 x+closedDatumExtension (t n).1.2 x))
  let Q:=fun n=>if ν.1=μ.1 then actualNonlinearTranslationGram (d n) χ ((A n).a (κ,ξ n)) μ.1 μ.2 ν.2 else 0
  have hQ:Tendsto Q atTop (𝓝 (if ν=μ then canonicalTranslationGram κ else 0)):=by
    by_cases h1:ν.1=μ.1
    · have hh:=moving_force_gram_limit A κ ξ hk₀ hk hH hρ hCg (by linarith) hη hCc.le
        (hχ.of_le (by norm_num)) hnear hχ01 hχcut hinside hpt μ.1 μ.2 ν.2
      have he(n:ℕ):p n*δ n*familyForceGram (A n) (κ,ξ n) hχ.continuous μ.1 μ.2 ν.2=
          actualNonlinearTranslationGram (d n) χ ((A n).a (κ,ξ n)) μ.1 μ.2 ν.2:=by
        have hi:∀i,ball ((d n).ξ i) (4*ρ)⊆Ω:=by
          dsimp only [d];rw [(A n).hdx];exact hinside _ (ξ n).property
        have hh:=familyForceGram_normalized (A n) (κ,ξ n) hχ.continuous hρ hχcut hi μ.1 μ.2 ν.2
        simpa only [d,δ,(A n).hdp,(A n).hdk] using hh
      change Tendsto (fun n=>p n*δ n*familyForceGram (A n) (κ,ξ n) hχ.continuous μ.1 μ.2 ν.2)
        atTop (𝓝 (if μ.2=ν.2 then canonicalTranslationGram κ else 0)) at hh
      simp only [he] at hh
      by_cases h2:ν.2=μ.2
      · have hν:ν=μ:=Prod.ext h1 h2
        simpa only [Q,if_pos h1,if_pos hν,if_pos h2.symm] using hh
      · have hν:ν≠μ:=fun h=>h2 (congrArg Prod.snd h)
        simpa only [Q,if_pos h1,if_neg hν,if_neg (Ne.symm h2)] using hh
    · have hν:ν≠μ:=fun h=>h1 (congrArg Prod.fst h)
      simp only [Q,if_neg h1,if_neg hν]
      exact tendsto_const_nhds
  have hzero:Tendsto (fun n=>M n+Q n) atTop (𝓝 0):=by
    apply squeeze_zero_norm' (a:=fun n=>Cb/p n)
    · filter_upwards [hpt.eventually_ge_atTop P] with n hn
      simpa only [Real.norm_eq_abs,M,Q,d,t,δ] using hbnd (p n) hn (A n) (G n) (B n) κ (ξ n) (hin n) ν μ
    · simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hpt).const_mul Cb
  simpa only [add_sub_cancel_right,zero_sub] using hzero.sub hQ

end PlanarArxiv.Construction
