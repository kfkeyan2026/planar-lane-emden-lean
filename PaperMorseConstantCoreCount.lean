import PaperMorseSharpWeightedMass
import PaperMorseBubbleMass
import LinearPoissonClassicalLimit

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

theorem scalar_limit_weight_eq (y:E) :
    translationCoefficientV 1/translationCoefficientU 1*
      Real.exp ((globalSolution (massRatioParameter globalSolution 1)).u ‖y‖)=
      Real.exp (equalProfile ‖y‖) := by
  rw [BoundedGap.actual_shape_at_one,(BoundedGap.actual_symmetric_profile (norm_nonneg y)).1]
  have hu:translationCoefficientU 1=Real.exp (1/2):=by
    norm_num only [translationCoefficientU,add_self_div_two,div_one,one_add_one_eq_two]
  have hv:translationCoefficientV 1=Real.exp (1/2):=by
    norm_num only [translationCoefficientV,one_add_one_eq_two]
  rw [hu,hv,div_self (Real.exp_pos _).ne',one_mul]

/-- No orthogonal family of actual normalized modes with nonzero constant
core limits can have more members than the original physical cores. The
weighted Gram limit is proved from the actual construction inside this lemma. -/
theorem actual_constant_core_family_card_le {N dM:ℕ} {Ω:Set E}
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
    (v:Fin dM→ℕ→E→ℝ) (c:Fin dM→Fin N→ℝ)
    (hvc:∀j n,ContinuousOn (v j n) (closure Ω))
    (hvb:∀j n,∀x∈closure Ω,|v j n x|≤1)
    (hc:∀j,∃i,c j i≠0)
    (hvl:∀j i R,TendstoUniformlyOn
      (fun n y=>v j n ((d n).ξ i+(d n).cellScale i • y))
      (fun _=>c j i) atTop (closedBall 0 R))
    (hort:∀n i j,i≠j→
      (∫x in Ω,(d n).sharpPotentialV (z n) x*(v i n x*v j n x))=0) : dM≤N := by
  apply GroundStateEnergy.constant_core_orthogonality_card_le c hc
  intro i j hij
  have hprod:∀a R,TendstoUniformlyOn
      (fun n y=>v i n ((d n).ξ a+(d n).cellScale a • y)*
        v j n ((d n).ξ a+(d n).cellScale a • y))
      (fun _=>c i a*c j a) atTop (closedBall 0 R):=by
    intro a
    exact local_uniform_product continuous_const continuous_const (hvl i a) (hvl j a)
  have ht:=actual_sharp_weighted_mass ho hb hg hholder hα hα1 hJ hk₀ hk hσ hm hρ hH
    hCg hCr hη hMZ hK hinside hdisj d hp hκ zero_lt_one z hz false
    (fun n x=>v i n x*v j n x) (fun a _=>c i a*c j a) (by norm_num : (0:ℝ)≤1)
    (fun n=>(hvc i n).mul (hvc j n)) (fun n x hx=>by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hvb i n x hx) (hvb j n x hx) (abs_nonneg _) zero_le_one)
    hprod
  change Tendsto (fun n=>∫x in Ω,(d n).sharpPotentialV (z n) x*(v i n x*v j n x)) atTop
    (𝓝 (∑a,∫y:E,(translationCoefficientV 1/translationCoefficientU 1*
      Real.exp ((globalSolution (massRatioParameter globalSolution 1)).u ‖y‖))*(c i a*c j a))) at ht
  simp only [scalar_limit_weight_eq,hort _ _ _ hij] at ht
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

end PlanarArxiv.Construction
