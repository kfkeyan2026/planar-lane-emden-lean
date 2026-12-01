import PaperMorseConstantCoreCount
import PaperMorseTranslationGram

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open RadialPower.ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

open GroundStateEnergy
open scoped InnerProductSpace

/-- Weighted physical moment for the centre tangent localized at one core.
The normalization is the sum of the two physical components. -/
theorem scaled_tangent_weighted_moment {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l r σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hdisj:∀ξ∈K,Pairwise (fun i j=>Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))))
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (hκ:Tendsto (fun n=>(d n).κ) atTop (𝓝 1))
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)
    (e T:ℕ→E→ℝ) (i:Fin N) (k:Fin 2) (v:Fin N→E)
    (hec:∀n,ContinuousOn (e n) (closure Ω)) (hTc:∀n,ContinuousOn (T n) (closure Ω))
    (heb:∀n x,x∈closure Ω→|e n x|≤1) {B:ℝ} (hB:0≤B)
    (hTb:∀n x,x∈closure Ω→|(d n).p*(d n).cellScale i*T n x|≤B)
    (hel:∀j R,TendstoUniformlyOn (fun n y=>e n ((d n).ξ j+(d n).cellScale j • y))
        (translationMode (v j)) atTop (closedBall 0 R))
    (hTl:∀j R,TendstoUniformlyOn (fun n y=>(d n).p*(d n).cellScale i*
        T n ((d n).ξ j+(d n).cellScale j • y))
        (fun y=>if j=i then (-2*Real.exp (1/2))*translationMode (EuclideanSpace.single k 1) y else 0)
        atTop (closedBall 0 R)):
    Tendsto (fun n=>(d n).p*(d n).cellScale i*
      (∫x in Ω,(d n).sharpPotentialV (z n) x*e n x*T n x)) atTop
      (𝓝 ((-2*Real.exp (1/2))*translationGramMass*(v i k))):=by
  classical
  let c:= -2*Real.exp (1/2)
  let t:=fun n x=>(d n).p*(d n).cellScale i*T n x
  let W:=fun (j:Fin N) (y:E)=>if j=i then c*translationMode (EuclideanSpace.single k 1) y else 0
  have hcont (b:E):Continuous (translationMode b):=by
    have hf:translationMode b=fun y:E=>(-4/(8+‖y‖^2))*inner ℝ y b:=funext fun y=>scalar_bubble_derivative y b
    rw [hf]
    fun_prop (disch:=intro x; positivity)
  have hW (j:Fin N):Continuous (W j):=by
    by_cases hji:j=i
    · simpa only [W,if_pos hji] using (hcont (EuclideanSpace.single k 1)).const_mul c
    · simpa only [W,if_neg hji] using (continuous_const : Continuous (fun _:E=>(0:ℝ)))
  have hprod (j:Fin N):∀R,TendstoUniformlyOn (fun n y=>e n ((d n).ξ j+(d n).cellScale j • y)*
      t n ((d n).ξ j+(d n).cellScale j • y)) (fun y=>translationMode (v j) y*W j y) atTop (closedBall 0 R):=
    local_uniform_product (hcont _) (hW j) (hel j) (hTl j)
  have ht:=actual_sharp_weighted_mass ho hb hg hholder hα hα1 hJ hk₀ hk hσ hm hρ hH
    hCg hCr hη hMZ hK hinside hdisj d hp hκ zero_lt_one z hz false
    (fun n x=>e n x*t n x) (fun j y=>translationMode (v j) y*W j y) hB
    (fun n=>(hec n).mul ((hTc n).const_mul _))
    (fun n x hx=>by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (heb n x hx) (hTb n x hx) (abs_nonneg _) zero_le_one) hprod
  change Tendsto (fun n=>∫x in Ω,(d n).sharpPotentialV (z n) x*(e n x*t n x)) atTop
    (𝓝 (∑j,∫y:E,(translationCoefficientV 1/translationCoefficientU 1*
    Real.exp ((globalSolution (massRatioParameter globalSolution 1)).u ‖y‖))*(translationMode (v j) y*W j y))) at ht
  simp only [scalar_limit_weight_eq] at ht
  have hsum:(∑j,∫y:E,Real.exp (equalProfile ‖y‖)*(translationMode (v j) y*W j y))=
      c*translationGramMass*(v i k):=by
    rw [Finset.sum_eq_single i]
    · simp only [W,if_true]
      have heq (y:E):Real.exp (equalProfile ‖y‖)*(translationMode (v i) y*(c*translationMode (EuclideanSpace.single k 1) y))=
          c*(Real.exp (equalProfile ‖y‖)*translationMode (v i) y*translationMode (EuclideanSpace.single k 1) y):=by ring
      simp_rw [heq]
      rw [integral_const_mul,(scalar_translation_gram _ _).2]
      simp [EuclideanSpace.inner_single_right,mul_assoc]
    · intro j _ hji
      simp [W,hji]
    · simp
  rw [hsum] at ht
  apply ht.congr'
  filter_upwards with n
  rw [←integral_const_mul]
  apply setIntegral_congr_fun ho.measurableSet
  intro x _
  dsimp only [t]
  ring

end PlanarArxiv.Construction
