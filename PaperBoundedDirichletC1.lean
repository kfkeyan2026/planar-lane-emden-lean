import PaperBoundedGreenUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear RadialPower.SignedGreen GreenOperator
local notation "E" => PlanarPDE.Plane

/-- The actual Green potential of an arbitrary L-infinity source has
uniform closed-C1 control. Every constant precedes the datum and its bound. -/
theorem bounded_potential_closed_C1_bound (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃A>0,∀f : E→ℝ,MemLp f ∞ (volume.restrict D.region) →
      Continuous (potential D hg f) ∧ ContDiffOn ℝ 1 (potential D hg f) (closure D.region) ∧
      IsH01Poisson D.region f (potential D hg f) ∧
      EqOn (potential D hg f) (fun _=>0) (frontier D.region) ∧
      ∀M : ℝ,0≤M → (∀ᵐy ∂volume.restrict D.region,|f y|≤M) →
        ∀x∈closure D.region,|potential D hg f x|+
          ‖fderivWithin ℝ (potential D hg f) (closure D.region) x‖≤A*M := by
  let μ := volume.restrict D.region
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  obtain ⟨A,hA,hbound⟩ := boundedGreenOperator_uniform_C1 D hg
  refine ⟨A,hA,?_⟩
  intro f hf
  let k : Lp ℝ ∞ μ := hf.toLp f
  have hk : k =ᵐ[μ] f := hf.coeFn_toLp
  have hpot : potential D hg k=potential D hg f := funext (potential_congr D hg hk)
  have hc := boundedGreenOperator_continuous_zero D hg k
  have hC := boundedGreenOperator_closed_C1 D hg k
  have hP := L2_source_green_isH01 D hg (infinityToRow D k)
    ((infinityToRow_ae D k).trans hk) (hf.mono_exponent (show (2:ENNReal)≤(∞:ENNReal) from le_top))
  have he : potential D hg (infinityToRow D k)=potential D hg f :=
    funext (potential_congr D hg ((infinityToRow_ae D k).trans hk))
  rw [he] at hP
  rw [hpot] at hc hC
  refine ⟨hc.1,hC,hP,hc.2,?_⟩
  intro M hM hb x hx
  have hkn : ‖k‖≤M := by
    rw [Lp.norm_toLp]
    have hnorm : ∀ᵐy ∂μ,‖f y‖≤M := by simpa only [Real.norm_eq_abs] using hb
    have hh := ENNReal.toReal_mono (ENNReal.ofReal_ne_top : ENNReal.ofReal M≠(∞:ENNReal))
      (eLpNormEssSup_le_of_ae_bound hnorm)
    simpa only [eLpNorm_exponent_top,ENNReal.toReal_ofReal hM] using hh
  have hh := hbound k x hx
  rw [hpot] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hkn hA.le)

/-- Original C2 bounded-source regularity for every actual continuous weak
representative. The source is only essentially bounded and measurable. -/
theorem bounded_forcing_existing_solution_C1 {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ∃C : ℝ,0<C ∧ ∀f : E→ℝ,AEStronglyMeasurable f (volume.restrict Ω) →
      ∀M : ℝ,0≤M → (∀ᵐx ∂volume.restrict Ω,|f x|≤M) →
      ∀Q : E→ℝ,IsH01Poisson Ω f Q → ContinuousOn Q (closure Ω) →
        ContDiffOn ℝ 1 Q (closure Ω) ∧ EqOn Q (fun _=>0) (frontier Ω) ∧
        ∀x∈closure Ω,|Q x|+‖fderivWithin ℝ Q (closure Ω) x‖≤C*M := by
  by_cases hne : Ω.Nonempty
  swap
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨1,by norm_num,?_⟩
    intro f hf M hM hfM Q hQ hQc
    simp [he]
  let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨A,hA,hmain⟩ := bounded_potential_closed_C1_bound D hg
  refine ⟨A,hA,?_⟩
  intro f hf M hM hfM Q hQ hQc
  have hfTop : MemLp f ∞ (volume.restrict Ω) :=
    MemLp.of_bound hf M (by simpa only [Real.norm_eq_abs] using hfM)
  obtain ⟨hPc,hP1,hP,hPz,hbP⟩ := hmain f hfTop
  have he : EqOn Q (potential D hg f) (closure Ω) :=
    continuous_dirichlet_representatives_unique hΩ hb hQ hP hQc hPc.continuousOn
  refine ⟨hP1.congr he,fun x hx => (he (frontier_subset_closure hx)).trans (hPz hx),?_⟩
  intro x hx
  rw [he hx,fderivWithin_congr he (he hx)]
  exact hbP M hM hfM x hx

end PlanarArxiv.Construction
