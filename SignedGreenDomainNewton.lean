import SignedGreenNewtonHolder
import SignedGreenNewtonVariational

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.SignedGreen
open RadialPower.ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Bounded measurable forcing on the actual domain, with no supplied L1,
L2, or regularity assumptions, produces the same Newton C1,alpha function
and its true all-H01 forcing identity. -/
theorem domain_bounded_newton_C1_holder {Ω : Set E} (hΩ : IsOpen Ω)
    {R a : ℝ} (hR : 0<R) (hΩR : Ω⊆closedBall 0 R) (ha : 0<a) (ha1 : a<1) :
    ∃ C : ℝ,0<C ∧ ∀ (f : E → ℝ), AEStronglyMeasurable f (volume.restrict Ω) →
      ∀ M : ℝ,0≤M → (∀ᵐ x ∂volume.restrict Ω, |f x|≤M) →
      ∃ N : E → ℝ, ContDiff ℝ 1 N ∧
        EqOn N (newtonPotential (Ω.indicator f)) (closedBall 0 R) ∧
        (∀ x,|N x|+‖fderiv ℝ N x‖≤C*M) ∧
        (∀ x y,‖x‖≤R → ‖y‖≤R → ‖fderiv ℝ N x-fderiv ℝ N y‖≤C*M*‖x-y‖^a) ∧
        ∀ (wN : DeGiorgi.MemW1pWitness 2 N Ω) (v : E → ℝ), DeGiorgi.MemH01 v Ω →
          ∀ wv : DeGiorgi.MemW1pWitness 2 v Ω,
            IntegrableOn (fun x=>f x*v x) Ω ∧
            (∫ x in Ω,⟪wN.weakGrad x,wv.weakGrad x⟫_ℝ)=∫ x in Ω,f x*v x := by
  obtain ⟨C,hC,hmain⟩ := bounded_newtonPotential_C1_holder_extension hR ha ha1
  refine ⟨C,hC,?_⟩
  intro f hf M hM hb
  have hΩb : Bornology.IsBounded Ω := isBounded_closedBall.subset hΩR
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hf1 : MemLp f 1 (volume.restrict Ω) :=
    MemLp.of_bound hf M (by simpa only [Real.norm_eq_abs] using hb)
  have hf2 : MemLp f 2 (volume.restrict Ω) :=
    MemLp.of_bound hf M (by simpa only [Real.norm_eq_abs] using hb)
  let g := Ω.indicator f
  have hg : Integrable g := (integrable_indicator_iff hΩ.measurableSet).mpr
    (memLp_one_iff_integrable.mp hf1)
  have hs : ∀ᵐ y ∂volume, y∉closedBall 0 R → g y=0 :=
    Eventually.of_forall fun y hy=> indicator_of_notMem (fun hym=>hy (hΩR hym)) f
  have hb' : ∀ᵐ y ∂volume, |g y|≤M := by
    have hh : ∀ᵐ y ∂volume,y∈Ω → |f y|≤M := (ae_restrict_iff' hΩ.measurableSet).mp hb
    filter_upwards [hh] with y hy
    by_cases hym : y∈Ω
    · simpa only [g,indicator_of_mem hym] using hy hym
    · simpa only [g,indicator_of_notMem hym,abs_zero] using hM
  obtain ⟨N,hN,he,hB,hH⟩ := hmain g hg hs M hM hb'
  refine ⟨N,hN,he,hB,hH,?_⟩
  intro wN v hv wv
  have hg2 : MemLp g 2 (volume.restrict Ω) :=
    MemLp.of_bound hg.aestronglyMeasurable.restrict M
      (by simpa only [Real.norm_eq_abs] using ae_restrict_of_ae hb')
  have ht := (newton_extension_all_h01 hΩ hΩb hR hΩR hg hg2 hs hN he wN v hv wv).2
  refine ⟨hf2.integrable_mul wv.memLp,ht.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  simp only [g,indicator_of_mem hx]

end RadialPower.SignedGreen
