import ProjectionClassicalLocalGraphH4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem euclideanGraphLift_zero : euclideanGraphLift (fun _ => 0) = id := by
  ext x i
  fin_cases i
  · rfl
  · change x 1+0=x 1
    ring

/-- A true interior patch is obtained by translating the point to positive
height, using the proved three-cutoff H4 chain with zero graph, and returning
the same genuine classical representative. No interior regularity is assumed. -/
theorem original_interior_classical_patch {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {x : V} (hx : x ∈ Ω) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∀ f P : V → ℝ, ContDiff ℝ 2 f → ProjectionWeak.IsH01Poisson Ω f P →
        ∃ v : V → ℝ, Continuous v ∧ ContDiffOn ℝ 2 v (closure Ω ∩ U) ∧
          (v =ᵐ[volume.restrict (Ω ∩ U)] P) ∧ EqOn v (fun _ => 0) (frontier Ω ∩ U) := by
  classical
  let c : V := coordinatesToPlane (0,1)
  let T := Rigid.chart (LinearIsometryEquiv.refl ℝ V) (x-c)
  let S := T ⁻¹' Ω
  have hTc : T c = x := by change c+(x-c)=x; abel
  have hS : IsOpen S := hΩ.preimage T.continuous
  have hT : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hcS : c ∈ S ∩ UpperHalfPlane := ⟨by change T c ∈ Ω; rwa [hTc],by norm_num [c,coordinatesToPlane]⟩
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp (hS.inter hT) c hcS
  have hzero : ContDiff ℝ 4 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hzc : HasCompactSupport (fun _ : ℝ => (0 : ℝ)) := by simp [HasCompactSupport]
  have hlocal : ∀ y ∈ ball c R, y ∈ euclideanGraphLift (fun _ => 0) ⁻¹' S ↔ y ∈ UpperHalfPlane := by
    intro y hy
    rw [euclideanGraphLift_zero]
    exact iff_of_true (hball hy).1 (hball hy).2
  obtain ⟨r,hr,hrR,η,hη,hηc,hηs,hη1,hall⟩ := local_graph_uniform_H4
    hS (Rigid.chart_preimage_bounded _ _ hΩb) hzero hzc hR hlocal
  let U := T '' ball c r
  have hUΩ : U ⊆ Ω := by
    rintro y ⟨z,hz,rfl⟩
    exact (hball (ball_subset_ball hrR.le hz)).1
  refine ⟨U,T.isOpenMap _ isOpen_ball,⟨c,mem_ball_self hr,hTc⟩,hUΩ,?_⟩
  intro f P hf hP
  have hPr := Rigid.isH01Poisson_comp_chart (LinearIsometryEquiv.refl ℝ V) (x-c) hΩ hP
  obtain ⟨hpoisson,hagree,w,hw2,hw3⟩ := hall (f ∘ T) (P ∘ T)
    (hf.comp (Rigid.chart_contDiff _ _)) hPr
  let z : V → ℝ := fun y => η y*(euclideanGraphLift (fun _ => 0) ⁻¹' S).indicator
    ((P ∘ T) ∘ euclideanGraphLift (fun _ => 0)) y
  have hz0 : DeGiorgi.MemH01 z UpperHalfPlane := hpoisson.2.1
  let wd (i : Fin 2) := (hw2 i).choose
  let wdd (i j : Fin 2) := (hw3 i (wd i) j).choose
  let wddd (i j k : Fin 2) := ((hw3 i (wd i) j).choose_spec k).someWitness
  have hsupport : z =ᵐ[volume.restrict UpperHalfPlane] (tsupport η).indicator z := by
    filter_upwards [] with y
    by_cases hy : y ∈ tsupport η
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _
  have hc : 0 ≤ c 1 := by norm_num [c,coordinatesToPlane]
  obtain ⟨v,hv,ha,hv2,hz⟩ := compactH4_exists_classical_zero_trace hηc hz0 w wd wdd wddd hsupport hc hr
  have hae : v =ᵐ[volume.restrict (ball c r ∩ UpperHalfPlane)] P ∘ T := by
    have hh := ha.trans (hagree.aeEq_restrict (isOpen_ball.inter hT).measurableSet)
    simpa only [euclideanGraphLift_zero,Function.comp_id] using hh
  have hdom : ∀ y ∈ ball c R, T y ∈ Ω ↔ 0 < y 1 := by
    intro y hy
    exact iff_of_true (hball hy).1 (hball hy).2
  have hout := classical_original_patch T (Rigid.chart_contDiff _ _) (Rigid.chart_symm_contDiff _ _)
    (Rigid.chart_measurePreserving _ _) hΩ hc hr hrR hdom hv hv2 hae hz
  exact ⟨v ∘ T.symm,hout.1,hout.2.1,hout.2.2.1,hout.2.2.2.1⟩

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
