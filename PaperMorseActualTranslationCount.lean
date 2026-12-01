import PaperMorseTranslationGramCount
import PaperMorseConstantCoreCount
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

theorem actual_translation_core_family_card_le {N dM:ℕ} {Ω:Set E}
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
    (v:Fin dM→ℕ→E→ℝ) (c:Fin dM→Fin N→E)
    (hvc:∀j n,ContinuousOn (v j n) (closure Ω))
    (hvb:∀j n,∀x∈closure Ω,|v j n x|≤1)
    (hc:∀j,∃i,c j i≠0)
    (hvl:∀j i R,TendstoUniformlyOn
      (fun n y=>v j n ((d n).ξ i+(d n).cellScale i • y))
      (GroundStateEnergy.bubbleTranslation (c j i)) atTop (closedBall 0 R))
    (hort:∀n i j,i≠j→
      (∫x in Ω,(d n).sharpPotentialV (z n) x*(v i n x*v j n x))=0) :
    (∀i j,i≠j→GroundStateEnergy.translationCoreGram (c i) (c j)=0) ∧ dM≤2*N := by
  have hgram:∀i j,i≠j→GroundStateEnergy.translationCoreGram (c i) (c j)=0:=by
    intro i j hij
    have hprod:∀a R,TendstoUniformlyOn
        (fun n y=>v i n ((d n).ξ a+(d n).cellScale a • y)*
          v j n ((d n).ξ a+(d n).cellScale a • y))
        (fun y=>GroundStateEnergy.bubbleTranslation (c i a) y*
          GroundStateEnergy.bubbleTranslation (c j a) y) atTop (closedBall 0 R):=by
      intro a
      exact local_uniform_product (GroundStateEnergy.bubbleTranslation_continuous _)
        (GroundStateEnergy.bubbleTranslation_continuous _) (hvl i a) (hvl j a)
    have ht:=actual_sharp_weighted_mass ho hb hg hholder hα hα1 hJ hk₀ hk hσ hm hρ hH
      hCg hCr hη hMZ hK hinside hdisj d hp hκ zero_lt_one z hz false
      (fun n x=>v i n x*v j n x)
      (fun a y=>GroundStateEnergy.bubbleTranslation (c i a) y*GroundStateEnergy.bubbleTranslation (c j a) y)
      (by norm_num : (0:ℝ)≤1)
      (fun n=>(hvc i n).mul (hvc j n)) (fun n x hx=>by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul (hvb i n x hx) (hvb j n x hx) (abs_nonneg _) zero_le_one)
      hprod
    change Tendsto (fun n=>∫x in Ω,(d n).sharpPotentialV (z n) x*(v i n x*v j n x)) atTop
      (𝓝 (∑a,∫y:E,(translationCoefficientV 1/translationCoefficientU 1*
        Real.exp ((globalSolution (massRatioParameter globalSolution 1)).u ‖y‖))*
        (GroundStateEnergy.bubbleTranslation (c i a) y*GroundStateEnergy.bubbleTranslation (c j a) y))) at ht
    simp only [hort _ _ _ hij] at ht
    simp only [scalar_limit_weight_eq,←mul_assoc] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  refine ⟨hgram,GroundStateEnergy.translation_core_family_card_le c (fun j=>?_) hgram⟩
  obtain ⟨i,hi⟩:=hc j
  intro hz
  exact hi (congrFun hz i)

end PlanarArxiv.Construction
