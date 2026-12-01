import PaperMorseTangentMomentLimit
import PaperMorsePhysicalMultiplierLimit
import PaperMorseMeanTangentEnergy
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate
namespace PlanarArxiv.GroundStateEnergy
open Construction RadialPower.ProjectedLinear RadialPower.LinearInverse RadialPower.NonlinearFixedPoint
open RadialPower.ProjectionCell RadialPower.Geometric RadialPower.ReducedEquations
open RadialPower.TransportCorrection RadialPower.Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_mean_tangent_gram (D:PlanarPDE.Domain) {N:ℕ}
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier D.region,C2alphaGraphBoundaryAt α₀ D.region x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCc:0 < Ccorr)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N D.region)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ ζ:ℝ→ℝ} (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hχcut:∀s,2*ρ ≤ s→χ s=0)
    (hζ:ContDiff ℝ ∞ ζ) (hζabs:∀s≥0,|ζ s| ≤ 1)
    (hone:∀s,0 ≤ s→s ≤ 13*ρ/4→ζ s=1) (hcut:∀s,7*ρ/2 ≤ s→ζ s=0)
    (p:ℕ→ℝ) (hpt:Tendsto p atTop atTop)
    (A:∀n,ActualC1ReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η Ccorr C (p n) χ K)
    (G:ℕ→(closure D.region →ᵇ ℝ)→L[ℝ](closure D.region →ᵇ ℝ))
    (B:∀n,NondegenerateActualFamily (A n) (G n) hχ)
    (κ:Icc k₀ k₁) (ξ:ℕ→K) (hin:∀n,(ξ n:Fin N→E)∈interior K)
    (hκ:(κ:ℝ)=1) (hc:∀n,((A n).a (κ,ξ n)).c=0)
    (hp:∀n,2≤p n) (Z:∀n,PlanarPDE.Solution D (p n) (p n))
    (hZ:∀n,∀x∈D.region,(Z n).u x=((A n).d (κ,ξ n)).sumU x+((A n).a (κ,ξ n)).φ x ∧
      (Z n).v x=((A n).d (κ,ξ n)).sumV x+((A n).a (κ,ξ n)).ψ x)
    {q:Fin N→E} (hξ:Tendsto (fun n=>(ξ n:Fin N→E)) atTop (𝓝 q)):
    let d:=fun n=>(A n).d (κ,ξ n)
    let t:=fun (n:ℕ) (ν:Fin N×Fin 2)=>fderiv ℝ ((B n).T κ) (ξ n) (configurationCoordinateDirection ν.1 ν.2)
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    let prod:=canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ
    ∃s:ℕ→(Fin N×Fin 2)→Energy D.isOpen,
      (∀n ν,(j (s n ν):E→ℝ)=ᵐ[volume.restrict D.region]
        (fun x=>(closedDatumExtension (t n ν).1.1 x+closedDatumExtension (t n ν).1.2 x)/2)) ∧
      (∀n ν k,inner ℝ (groundStateSchur D (Z n) (hp n) (hp n) (s n ν)) k=
        ∑μ,(t n ν).2 μ*(∫x in D.region,(d n).testingWeight χ μ x*j k x)) ∧
      ∀ν β,Tendsto (fun n=>inner ℝ
        (groundStateSchur D (Z n) (hp n) (hp n) (p n • s n ν)) (p n • s n β)) atTop
        (𝓝 (prod/2*(fderiv ℝ (canonicalInteractionGradient D.isOpen hb hg) q
          (configurationCoordinateDirection ν.1 ν.2) β.1 β.2))) := by
  classical
  intro d t j prod
  have hex(n:ℕ)(ν:Fin N×Fin 2):∃s:Energy D.isOpen,
      (j s:E→ℝ)=ᵐ[volume.restrict D.region]
        (fun x=>(closedDatumExtension (t n ν).1.1 x+closedDatumExtension (t n ν).1.2 x)/2) ∧
      ∀k,inner ℝ (groundStateSchur D (Z n) (hp n) (hp n) s) k=
        ∑μ,(t n ν).2 μ*(∫x in D.region,(d n).testingWeight χ μ x*j k x):=
    actual_mean_tangent_energy D hb hg (A n) (B n) κ hκ (ξ n) (hin n) (hc n) (hp n) (Z n)
      (hZ n) (configurationCoordinateDirection ν.1 ν.2)
  choose s hs hpair using hex
  refine ⟨s,hs,hpair,?_⟩
  intro ν β
  let δ:=fun (n:ℕ) (μ:Fin N×Fin 2)=>Real.exp (-(p n*concentrationRate κ+((d n).z μ.1).1))
  let Hh:=fun μ:Fin N×Fin 2=>fderiv ℝ (canonicalInteractionGradient D.isOpen hb hg) q
    (configurationCoordinateDirection ν.1 ν.2) μ.1 μ.2
  let Q:=fun n μ=>∫x in D.region,(d n).testingWeight χ μ x*
    (closedDatumExtension (t n β).1.1 x+closedDatumExtension (t n β).1.2 x)
  have hfirst(μ:Fin N×Fin 2):Tendsto (fun n=>p n/δ n μ*(t n ν).2 μ) atTop
      (𝓝 ((-prod*Hh μ)/canonicalTranslationGram κ)):=
    actual_multiplier_derivative_limit D.isOpen hb hg hholder hα₀ hα₀1 hJ hk₀ hk
      hH hρ hCg (by linarith) hη hCc.le hK hsub hχ hnear hχ01 hχcut hinside hsep
      p hpt A G B κ ξ hin hc hξ (configurationCoordinateDirection ν.1 ν.2) μ.1 μ.2
  have hsecond(μ:Fin N×Fin 2):Tendsto (fun n=>(p n*δ n μ)*Q n μ) atTop
      (𝓝 (-(if β=μ then canonicalTranslationGram κ else 0))):=
    actual_ordinary_tangent_moment_limit D.isOpen hb hg hholder hα₀ hα₀1 hJ hk₀ hk
      hm hρ hH hCg hCc hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχ01 hχ hnear
      hχone hχcut hζ hζabs hone hcut p hpt A G B κ ξ hin β μ
  have hg0:canonicalTranslationGram κ≠0:=(canonicalTranslationGram_integrable_negative
    (hk₀.trans_le κ.property.1)).2.ne
  have hlim:=tendsto_finsetSum Finset.univ (fun μ _=>((hfirst μ).mul (hsecond μ)).div_const 2)
  have he(n:ℕ):inner ℝ (groundStateSchur D (Z n) (hp n) (hp n) (p n • s n ν)) (p n • s n β)=
      ∑μ,(p n/δ n μ*(t n ν).2 μ)*((p n*δ n μ)*Q n μ)/2:=by
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,hpair]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    have hint:(∫x in D.region,(d n).testingWeight χ μ x*j (s n β) x)=Q n μ/2:=by
      rw [←integral_div]
      apply integral_congr_ae
      exact (hs n β).mono fun x hx=>by dsimp only [Q];rw [hx];ring
    rw [hint]
    dsimp only [δ]
    field_simp [(Real.exp_pos _).ne']
  have hsum:(∑μ:Fin N×Fin 2,((-prod*Hh μ)/canonicalTranslationGram κ)*
      (-(if β=μ then canonicalTranslationGram κ else 0))/2)=prod/2*Hh β:=by
    rw [Finset.sum_eq_single β]
    · field_simp; simp
    · intro μ _ hμ;simp [Ne.symm hμ]
    · simp
  rw [hsum] at hlim
  exact hlim.congr' (Eventually.of_forall fun n=>(he n).symm)

end PlanarArxiv.GroundStateEnergy
