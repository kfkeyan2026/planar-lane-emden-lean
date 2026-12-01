import AllPathSourceRobinFiniteAtlas
import AllPathSourceRobinRigidDivergence
import SignedGreenKernelTransfer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace PlanarPDE.AllPathSourceRobin
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem finite_divergence_sum {ι : Type*} [Fintype ι]
    {F : ι → V → V} {x : V} (hF : ∀ i, DifferentiableAt ℝ (F i) x) :
    planarDivergence (fun y => ∑ i,F i y) x = ∑ i,planarDivergence (F i) x := by
  classical
  simp only [planarDivergence,fderiv_fun_sum (fun i _ => hF i),sum_apply]
  change (EuclideanSpace.proj 0 : V →L[ℝ] ℝ)
      (∑ i,fderiv ℝ (F i) x (EuclideanSpace.single 0 1))+
    (EuclideanSpace.proj 1 : V →L[ℝ] ℝ)
      (∑ i,fderiv ℝ (F i) x (EuclideanSpace.single 1 1)) = _
  rw [map_sum,map_sum,←Finset.sum_add_distrib]
  rfl

/-- Differentiation uses the genuine neighbourhood identity of the finite
partition. No boundary derivative is inferred from an equality only on Ω. -/
theorem partition_divergence_sum {ι : Type*} [Fintype ι]
    {O : Set V} (hO : IsOpen O) {w : ι → V → ℝ}
    (hw : ∀ i, ContDiff ℝ 1 (w i))
    (hsum : ∀ y ∈ O, ∑ i,w i y = 1) {F : V → V} {x : V}
    (hx : x ∈ O) (hF : DifferentiableAt ℝ F x) :
    ∑ i, planarDivergence (fun y => w i y • F y) x = planarDivergence F x := by
  classical
  have he : (fun y => ∑ i,w i y • F y) =ᶠ[𝓝 x] F := by
    filter_upwards [hO.mem_nhds hx] with y hy
    rw [←Finset.sum_smul,hsum y hy,one_smul]
  have hd (i : ι) : DifferentiableAt ℝ (fun y => w i y • F y) x := by
    convert! ((hw i).differentiable one_ne_zero x).smul hF using 1
  rw [←finite_divergence_sum hd]
  simp only [planarDivergence,he.fderiv_eq]

theorem interior_weighted_contDiff {Ω : Set V} (hΩ : IsOpen Ω)
    {w : V → ℝ} (hw : ContDiff ℝ 1 w) (hs : tsupport w ⊆ Ω)
    {F : V → V} (hF : ContDiffOn ℝ 1 F Ω) :
    ContDiff ℝ 1 (fun x => w x • F x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ Ω
  · exact hw.contDiffAt.smul ((hF x hx).contDiffAt (hΩ.mem_nhds hx))
  · have hz : w =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hs ht))
    have he : (fun y => w y • F y) =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
      filter_upwards [hz] with y hy
      simp only [hy,Pi.zero_apply,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem component_fderiv {F : V → V} {x : V}
    (hF : DifferentiableAt ℝ F x) (i : Fin 2) (v : V) :
    fderiv ℝ (fun y => F y i) x v = (fderiv ℝ F x v) i := by
  have hd := (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt
  exact congrArg (fun L : V →L[ℝ] ℝ => L v) hd.fderiv

theorem compact_vector_divergence_integral_zero {F : V → V}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (planarDivergence F) ∧ (∫ x,planarDivergence F x) = 0 := by
  have hcomp (i : Fin 2) : ContDiff ℝ 1 (fun y => F y i) :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.comp hF
  have hcompact (i : Fin 2) : HasCompactSupport (fun y => F y i) :=
    hc.comp_left (g := fun y : V => y i) (by simp)
  have h0 := RadialPower.SignedGreen.integrable_directional_fderiv (hcomp 0) (hcompact 0)
    (EuclideanSpace.single 0 1)
  have h1 := RadialPower.SignedGreen.integrable_directional_fderiv (hcomp 1) (hcompact 1)
    (EuclideanSpace.single 1 1)
  have he : planarDivergence F = fun x =>
      fderiv ℝ (fun y => F y 0) x (EuclideanSpace.single 0 1)+
      fderiv ℝ (fun y => F y 1) x (EuclideanSpace.single 1 1) := by
    funext x
    simp only [planarDivergence,component_fderiv (hF.differentiable one_ne_zero x)]
  rw [he]
  refine ⟨h0.add h1,?_⟩
  rw [integral_add h0 h1,
    RadialPower.SignedGreen.integral_directional_fderiv_eq_zero (hcomp 0) (hcompact 0),
    RadialPower.SignedGreen.integral_directional_fderiv_eq_zero (hcomp 1) (hcompact 1),zero_add]

/-- The true interior weight contributes zero to the domain Gauss sum.
Only interior C1 of the original vector field is required. -/
theorem interior_weighted_divergence_integral_zero {Ω : Set V} (hΩ : IsOpen Ω)
    {w : V → ℝ} (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ Ω) {F : V → V} (hF : ContDiffOn ℝ 1 F Ω) :
    IntegrableOn (planarDivergence (fun y => w y • F y)) Ω ∧
      (∫ x in Ω,planarDivergence (fun y => w y • F y) x) = 0 := by
  obtain ⟨hi,hzero⟩ := compact_vector_divergence_integral_zero
    (interior_weighted_contDiff hΩ hw hs hF) (hc.smul_right (f' := F))
  refine ⟨hi.integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ?_,hzero]
  intro x hx
  have hz : w =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hs ht))
  have he : (fun y => w y • F y) =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
    filter_upwards [hz] with y hy
    simp only [hy,Pi.zero_apply,zero_smul]
  have hd : HasFDerivAt (fun y => w y • F y) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : V) x).congr_of_eventuallyEq he
  rw [planarDivergence,hd.fderiv]
  simp

end PlanarPDE.AllPathSourceRobin
