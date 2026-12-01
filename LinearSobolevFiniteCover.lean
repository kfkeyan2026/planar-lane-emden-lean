import LinearWeakFiniteCover
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators ENNReal ContDiff
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem memLp_two_union {U V:Set E} {f:E→ℝ}
    (hu:MemLp f 2 (volume.restrict U))
    (hv:MemLp f 2 (volume.restrict V)) : MemLp f 2 (volume.restrict (U∪V)) :=
  (memLp_two_iff_integrable_sq (aestronglyMeasurable_union_iff.mpr
    ⟨hu.aestronglyMeasurable,hv.aestronglyMeasurable⟩)).mpr
    (IntegrableOn.union hu.integrable_sq hv.integrable_sq)

private theorem weak_derivative_congr_gradient {U:Set E} {f g h:E→ℝ} {j:Fin 2}
    (hg:DeGiorgi.HasWeakPartialDeriv j g f U) (heq:g =ᵐ[volume.restrict U] h) :
    DeGiorgi.HasWeakPartialDeriv j h f U := by
  intro φ hφ hc hs
  rw [hg φ hφ hc hs]
  congr 1
  exact integral_congr_ae (heq.mono (fun x hx=>by
    change g x*φ x=h x*φ x
    rw [hx]))

/-- The derivative fields on two open sets agree on their overlap by weak
uniqueness; a measurable piecewise field therefore glues their actual witnesses. -/
theorem memW12_union {U V:Set E} (hU:IsOpen U) (hV:IsOpen V) {f:E→ℝ}
    (hu:DeGiorgi.MemW1p 2 f U) (hv:DeGiorgi.MemW1p 2 f V) :
    DeGiorgi.MemW1p 2 f (U∪V) := by
  classical
  have hf:=memLp_two_union hu.1 hv.1
  refine ⟨hf,?_⟩
  intro j
  obtain ⟨gu,hgu,hdu⟩:=hu.2 j
  obtain ⟨gv,hgv,hdv⟩:=hv.2 j
  have hsame:gu =ᵐ[volume.restrict (U∩V)] gv :=
    (hdu.restrict (hU.inter hV) inter_subset_left).ae_eq (hU.inter hV)
      (hdv.restrict (hU.inter hV) inter_subset_right)
      ((hgu.mono_measure (Measure.restrict_mono_set volume inter_subset_left)).locallyIntegrable
        (by norm_num))
      ((hgv.mono_measure (Measure.restrict_mono_set volume inter_subset_right)).locallyIntegrable
        (by norm_num))
  let g:=U.piecewise gu gv
  have heU:gu =ᵐ[volume.restrict U] g := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    simp [g,hx]
  have heV:gv =ᵐ[volume.restrict V] g := by
    change ∀ᵐx∂volume.restrict (U∩V),gu x=gv x at hsame
    change ∀ᵐx∂volume.restrict V,gv x=g x
    rw [ae_restrict_iff' (hU.inter hV).measurableSet] at hsame
    rw [ae_restrict_iff' hV.measurableSet]
    filter_upwards [hsame] with x hx hxV
    by_cases hxU:x∈U
    · simp [g,hxU,hx ⟨hxU,hxV⟩]
    · simp [g,hxU]
  have hg:=memLp_two_union (hgu.ae_eq heU) (hgv.ae_eq heV)
  refine ⟨g,hg,?_⟩
  let W:Bool→Set E:=fun b=>if b then U else V
  apply hasWeakPartialDeriv_finite_open_cover (hU.union hV) W
    (by intro b; cases b <;> assumption)
    (by intro x hx; rcases hx with hx|hx
        · exact mem_iUnion.mpr ⟨true,hx⟩
        · exact mem_iUnion.mpr ⟨false,hx⟩)
    (hf.locallyIntegrable (by norm_num)) (hg.locallyIntegrable (by norm_num))
  intro b
  cases b
  · have he:(U∪V)∩V=V:=inter_eq_right.mpr subset_union_right
    simpa only [W,Bool.false_eq_true,if_false,he] using weak_derivative_congr_gradient hdv heV
  · have he:(U∪V)∩U=U:=inter_eq_right.mpr subset_union_left
    simpa only [W,if_true,he] using weak_derivative_congr_gradient hdu heU

theorem memW12_finite_union {ι:Type*} (s:Finset ι) (U:ι→Set E)
    (hU:∀i,IsOpen (U i)) {f:E→ℝ} (hf:∀i∈s,DeGiorgi.MemW1p 2 f (U i)) :
    DeGiorgi.MemW1p 2 f (⋃i∈s,U i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,iUnion_of_empty]
    refine ⟨by simp,fun j=>⟨0,by simp,?_⟩⟩
    intro φ hφ hc hs
    simp
  | @insert a s ha ih =>
    have hrest:=ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))
    have hhead:=hf a (Finset.mem_insert_self a s)
    simpa only [Finset.set_biUnion_insert] using memW12_union (hU a)
      (isOpen_iUnion (fun i=>isOpen_iUnion (fun _=>hU i))) hhead hrest

/-- Finite local W12 membership gives global W12 membership without assuming
global derivative fields or any target gradient integrability. -/
theorem memW12_finite_open_cover {ι:Type*} [Fintype ι]
    {Ω:Set E} (hΩ:IsOpen Ω) (U:ι→Set E) (hU:∀i,IsOpen (U i))
    (hcover:Ω⊆⋃i,U i) {f:E→ℝ}
    (hf:∀i,DeGiorgi.MemW1p 2 f (Ω∩U i)) : DeGiorgi.MemW1p 2 f Ω := by
  classical
  have hh:=memW12_finite_union Finset.univ (fun i=>Ω∩U i)
    (fun i=>hΩ.inter (hU i)) (fun i _=>hf i)
  apply (hh.someWitness.restrict hΩ ?_).memW1p
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp (hcover hx)
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_univ i,hx,hi⟩⟩

/-- Genuine second Sobolev order glues over a finite open cover. Gradient
uniqueness identifies each restriction of the constructed global witness with
the local second-order witnesses before the second gluing step. -/
theorem MemW2.finite_open_cover {ι:Type*} [Fintype ι]
    {Ω:Set E} (hΩ:IsOpen Ω) (U:ι→Set E) (hU:∀i,IsOpen (U i))
    (hcover:Ω⊆⋃i,U i) {f:E→ℝ} (hf:∀i,MemW2 f (Ω∩U i)) : MemW2 f Ω := by
  let w:DeGiorgi.MemW1pWitness 2 f Ω:=
    (memW12_finite_open_cover hΩ U hU hcover (fun i=>(hf i).memW1p)).someWitness
  refine ⟨w,fun j=>memW12_finite_open_cover hΩ U hU hcover ?_⟩
  intro i
  exact (hf i).gradient_memW12 (hΩ.inter (hU i))
    (w.restrict (hΩ.inter (hU i)) inter_subset_left) j

end RadialPower.ProjectionBoundaryRegularity
