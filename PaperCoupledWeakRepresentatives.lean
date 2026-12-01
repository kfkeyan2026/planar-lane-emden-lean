import PaperBoundedGreenWeak
import PaperSharpEquationBridge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An L2 forcing gives a continuous representative of every actual H01
solution on the original C2 domain, including the empty-domain case. -/
theorem L2_weak_continuous_representative {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {f u : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hu : IsH01Poisson Ω f u) :
    ∃ v : E → ℝ, v =ᵐ[volume.restrict Ω] u ∧
      ContinuousOn v (closure Ω) ∧ IsH01Poisson Ω f v := by
  by_cases hne : Ω.Nonempty
  · let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
    let r : ℝ≥0∞ := ENNReal.ofReal (((2:ℝ)+1)/2)
    let : Fact (1 ≤ r) := ⟨by dsimp [r]; norm_num⟩
    let : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    have hfr : MemLp f r (volume.restrict Ω) := hf.mono_exponent (by dsimp [r]; norm_num)
    let k := hfr.toLp f
    let v := GreenOperator.potential D hg k
    have hv : IsH01Poisson Ω f v :=
      GreenOperator.L2_source_green_isH01 D hg k hfr.coeFn_toLp hf
    have hc := (GreenOperator.continuous_zero_boundary D hg
      (by norm_num : (2:ℝ)≤2) k).1
    exact ⟨v,hv.ae_unique hΩ hb hu,hc.continuousOn,hv⟩
  · have he : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have ha : u =ᵐ[volume.restrict Ω] (fun _ : E => (0:ℝ)) := by simp [Filter.EventuallyEq,he]
    exact ⟨fun _ => 0,ha.symm,continuousOn_const,hu.congr_ae ha⟩

/-- Source equality almost everywhere preserves the original variational
identity and every H01 test, without continuity of either source. -/
theorem poisson_source_congr_ae {Ω : Set E} {f g u : E → ℝ}
    (hu : IsH01Poisson Ω f u) (he : f =ᵐ[volume.restrict Ω] g) :
    IsH01Poisson Ω g u := by
  refine ⟨hu.1,?_⟩
  intro w φ hφ wφ
  obtain ⟨hi,hv⟩ := hu.2 w φ hφ wφ
  have hp : (fun x => f x*φ x) =ᵐ[volume.restrict Ω] (fun x => g x*φ x) :=
    he.mono (fun x hx => congrArg (fun t => t*φ x) hx)
  exact ⟨hi.congr hp,hv.trans (integral_congr_ae hp)⟩

private theorem closed_continuous_memLp {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : ContinuousOn f (closure Ω)) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
  apply MemLp.of_bound ((hf.aestronglyMeasurable_of_isCompact hb.isCompact_closure
    isClosed_closure.measurableSet).mono_measure
      (Measure.restrict_mono_set volume subset_closure)) C
  filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
  exact hC x (subset_closure hx)

/-- Arbitrary H01 weak representatives of the coupled prescribed-moment
system have simultaneous continuous representatives, with identical shared
multipliers and moments. No boundary values of an arbitrary AE representative
are evaluated. -/
theorem prescribed_coupled_continuous_representatives {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {a b f g u v : E → ℝ} {q : ι → E → ℝ} {c r : ι → ℝ}
    (ha : ContinuousOn a (closure Ω)) (hb' : ContinuousOn b (closure Ω))
    (hf : ContinuousOn f (closure Ω)) (hgg : ContinuousOn g (closure Ω))
    (hq : ∀i,ContinuousOn (q i) (closure Ω))
    (hu : IsH01Poisson Ω (fun x => a x*v x+(f x+∑i,c i*q i x)) u)
    (hv : IsH01Poisson Ω (fun x => b x*u x+(g x+∑i,c i*q i x)) v)
    (hm : ∀i,(∫x in Ω,q i x*(u x+v x))=r i) :
    ∃ U V : E → ℝ, U =ᵐ[volume.restrict Ω] u ∧ V =ᵐ[volume.restrict Ω] v ∧
      ContinuousPrescribedCoupledSolution Ω a b q f g U V c r := by
  have hQ : ContinuousOn (fun x => ∑i,c i*q i x) (closure Ω) :=
    continuousOn_finsetSum _ (fun i _ => (hq i).const_mul (c i))
  have hu2 := hu.1.1.someWitness.memLp
  have hv2 := hv.1.1.someWitness.memLp
  have hF : MemLp (fun x => a x*v x+(f x+∑i,c i*q i x)) 2 (volume.restrict Ω) :=
    (hv2.mul' (closed_continuous_memLp hΩ hb ha ∞)).add
      (closed_continuous_memLp hΩ hb (hf.add hQ) 2)
  have hG : MemLp (fun x => b x*u x+(g x+∑i,c i*q i x)) 2 (volume.restrict Ω) :=
    (hu2.mul' (closed_continuous_memLp hΩ hb hb' ∞)).add
      (closed_continuous_memLp hΩ hb (hgg.add hQ) 2)
  obtain ⟨U,hU,hUc,hUw⟩ := L2_weak_continuous_representative hΩ hb hg hF hu
  obtain ⟨V,hV,hVc,hVw⟩ := L2_weak_continuous_representative hΩ hb hg hG hv
  refine ⟨U,V,hU,hV,hUc,hVc,?_,?_,?_⟩
  · apply poisson_source_congr_ae hUw
    filter_upwards [hV] with x hx
    simp only [hx]
  · apply poisson_source_congr_ae hVw
    filter_upwards [hU] with x hx
    simp only [hx]
  · intro i
    calc
      (∫x in Ω,q i x*(U x+V x)) = ∫x in Ω,q i x*(u x+v x) := by
        apply integral_congr_ae
        filter_upwards [hU,hV] with x hx hy
        rw [hx,hy]
      _ = r i := hm i

end PlanarArxiv.Construction
