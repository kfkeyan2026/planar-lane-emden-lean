import NonlinearFullyLocalEnergy
import NonlinearSpatialW22Algebra
import ProjectionGraphInitialNorm
import ProjectionNestedQuantitativeH2
import ProjectionTripleCutoffNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Genuine boundary H2 from local bounded forcing and a local
supremum bound on the physical cutoff support. All cutoffs and graph geometry precede the solution;
no Sobolev norm or localized variational equation is an input. -/
theorem graph_local_H2_of_fully_local_sup
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {χ : ℝ→ℝ} (hχ : ContDiff ℝ 2 χ) (hcχ : HasCompactSupport χ)
    {η ηb ζ : E→ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hηb : ContDiff ℝ 1 ηb) (hcηb : HasCompactSupport ηb)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    {D : Set E} (hD : IsOpen D) (hDS : D⊆euclideanGraphLift χ ⁻¹' Ω) (hDH : D⊆HP)
    (hs : tsupport η∩HP⊆D) (hone : EqOn ηb (fun _=>1) D)
    (hζone : ∀x∈tsupport ηb,ζ (euclideanGraphLift χ x)=1)
    (hdom : ∀x∈tsupport η,x∈euclideanGraphLift χ ⁻¹' Ω↔x∈HP) :
    ∃C : ℝ,0 < C ∧ ∀f u : E→ℝ,Continuous f→IsH01Poisson Ω f u→
      ∀a : ℝ,0 ≤ a→(∀x∈Ω∩tsupport ζ,|u x| ≤ a)→(∀x∈Ω∩tsupport ζ,|f x| ≤ a)→
      HasActualW22Bound (graphCutoffProfile Ω χ η u) HP (C*a) := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_cast)
  have hHP : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨A,hA,hEnergy⟩ := cutoff_poisson_w12_of_fully_local_sup_uniform hΩ hb hζ hcζ
  obtain ⟨B,hB,hBase⟩ := compact_graph_initial_uniform_w12Size_le hχ1 hcχ hηb hcηb
  obtain ⟨L,hL,hH2⟩ := localized_graph_poisson_H2_uniform_norm hχ hcχ hη2 hcη
  have hηLp : MemLp η 2 (volume.restrict HP) :=
    (hη.continuous.memLp_of_hasCompactSupport hcη).mono_measure Measure.restrict_le_self
  let Q:=l2Size HP η
  have hQ : 0 ≤ Q := l2Size_nonneg _ _
  refine ⟨L*(Q+B*A),by positivity,?_⟩
  intro f u hf hu a ha hua hfa
  obtain ⟨hcut,hcutBound⟩ := hEnergy f u hu a ha hua hfa
  let w:=hcut.1.someWitness
  let v:=fun x:E=>ηb x*(euclideanGraphLift χ ⁻¹' Ω).indicator
    ((fun y=>ζ y*u y)∘euclideanGraphLift χ) x
  obtain ⟨wv,hwb⟩ := hBase Ω HP hΩ hHP (fun y=>ζ y*u y) hcut w
  have hvb : w12Size wv ≤ B*A*a := by
    have hh := hwb.trans (mul_le_mul_of_nonneg_left (hcutBound w) hB.le)
    simpa only [mul_assoc] using hh
  have hζD (x : E) (hx : x∈D) : ζ (euclideanGraphLift χ x)=1 := by
    apply hζone x
    apply subset_closure
    show ηb x≠0
    rw [hone hx]
    norm_num
  have he : EqOn v (u∘euclideanGraphLift χ) D := by
    intro x hx
    simp only [v,indicator_of_mem (hDS hx),Function.comp_apply,hone hx,hζD x hx,one_mul]
  have hsourceLp : MemLp (fun x=>η x*f (euclideanGraphLift χ x)) 2 (volume.restrict HP) :=
    ((hη.continuous.mul (hf.comp (euclideanGraphLift_contDiff hχ).continuous)).memLp_of_hasCompactSupport
      hcη.mul_right).mono_measure Measure.restrict_le_self
  have hsbound : l2Size HP (fun x=>η x*f (euclideanGraphLift χ x)) ≤ a*Q := by
    apply l2Size_le_mul hsourceLp hηLp
    filter_upwards [ae_restrict_mem hHP.measurableSet] with x hx
    by_cases hxη : x∈tsupport η
    · have hxD:=hs ⟨hxη,hx⟩
      have hζx:=hζD x hxD
      have hh:=hfa (euclideanGraphLift χ x) ⟨hDS hxD,subset_closure (by
        show ζ (euclideanGraphLift χ x)≠0
        rw [hζx]
        norm_num)⟩
      rw [norm_mul,Real.norm_eq_abs (f _)]
      exact (mul_le_mul_of_nonneg_left hh (norm_nonneg (η x))).trans_eq (mul_comm _ _)
    · rw [image_eq_zero_of_notMem_tsupport hxη]
      simp
  have hlocal:=compact_C2_localized_graph_poisson hΩ hb hHP hχ hcχ hη hcη hdom hf hu
  obtain ⟨wout,hreg,hbound⟩ := hH2 Ω D hD hDS hDH f u v hs wv hsourceLp he hlocal
  let wd:=fun j=>(hreg j).someWitness
  refine ⟨wout,wd,?_⟩
  exact (hbound wd).trans ((mul_le_mul_of_nonneg_left (add_le_add hsbound hvb) hL.le).trans_eq (by ring))

end RadialPower.Residual.Spatial

