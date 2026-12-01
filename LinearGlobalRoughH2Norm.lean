import LinearPhysicalRoughH2Norm
import LinearInteriorRoughH2
import LinearSobolevCoverNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal BigOperators
namespace RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem finite_C4_original_boundary_H2_patch_norm
    (e : E ≃ₗᵢ[ℝ] E) (a : E) {Ω W : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hW : IsOpen W)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ W)
    (hgraph : ∀ y ∈ W, Rigid.chart e a y ∈ Ω ↔ ψ (y 0) < y 1) :
    ∃ U : Set E, IsOpen U ∧
      Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) ∈ U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f P : E → ℝ, MemLp f 2 (volume.restrict Ω) →
        ProjectionWeak.IsH01Poisson Ω f P → MemW2 P (Ω ∩ U) ∧
        ∀ (w : DeGiorgi.MemW1pWitness 2 P (Ω ∩ U))
          (wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) (Ω ∩ U)),
          w22Size w wd ≤ C*l2Size Ω f := by
  obtain ⟨s,_hs,_hsI,χ,hχ,hχc,_heq,heqc,R,hR,hlocal,_rest⟩ :=
    Rigid.rigid_finite_C4_uniform_rough_localized_H2 e a hΩ hW hI hψ hc hbase hgraph
  obtain ⟨r,hr,_hrR,C,hC,hCb⟩ :=
    oriented_local_original_H2_norm e a hΩ hb hχ hχc hR hlocal
  let c0 := coordinatesToPlane (c,0)
  let T := orientedGraphChart e a (hχ.of_le (by norm_num))
  have hcenter : T c0 = Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) := by
    apply congrArg (Rigid.chart e a)
    ext i
    fin_cases i
    · rfl
    · change 0 + χ c = 0 + ψ c
      rw [heqc]
  exact ⟨T '' ball c0 r,T.isOpenMap _ isOpen_ball,
    ⟨c0,mem_ball_self hr,hcenter⟩,C,hC,hCb⟩

theorem original_interior_H2_patch_norm {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ f P : E → ℝ, MemLp f 2 (volume.restrict Ω) →
        ProjectionWeak.IsH01Poisson Ω f P → MemW2 P (Ω ∩ U) ∧
        ∀ (w : DeGiorgi.MemW1pWitness 2 P (Ω ∩ U))
          (wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) (Ω ∩ U)),
          w22Size w wd ≤ C*l2Size Ω f := by
  let c : E := coordinatesToPlane (0,1)
  let e := LinearIsometryEquiv.refl ℝ E
  let a := x-c
  let T := Rigid.chart e a
  let S := T ⁻¹' Ω
  have hTc : T c = x := by change c+(x-c)=x; abel
  have hS : IsOpen S := hΩ.preimage T.continuous
  have hhalf : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hcS : c ∈ S ∩ HalfPlane :=
    ⟨by change T c ∈ Ω; rwa [hTc],by norm_num [c,coordinatesToPlane]⟩
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp (hS.inter hhalf) c hcS
  have hzero : ContDiff ℝ 4 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hzc : HasCompactSupport (fun _ : ℝ => (0 : ℝ)) := by simp [HasCompactSupport]
  have hlocal : ∀ y ∈ ball c R,
      y ∈ euclideanGraphLift (fun _ => 0) ⁻¹' S ↔ y ∈ HalfPlane := by
    intro y hy
    rw [euclideanGraphLift_zero]
    exact iff_of_true (hball hy).1 (hball hy).2
  obtain ⟨r,hr,_hrR,C,hC,hCb⟩ := oriented_local_original_H2_norm e a hΩ hb hzero hzc hR hlocal
  have hTzero : orientedGraphChart e a
      (show ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)) from contDiff_const) = T := by
    apply Homeomorph.ext
    intro y
    change Rigid.chart e a (euclideanGraphLift (fun _ => 0) y) = T y
    rw [euclideanGraphLift_zero]
    rfl
  refine ⟨T '' ball c r,T.isOpenMap _ isOpen_ball,⟨c,mem_ball_self hr,hTc⟩,C,hC,?_⟩
  rw [hTzero] at hCb
  exact hCb

theorem finite_C4_physical_H2_patch_norm_at {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {x : E} (hx : x ∈ closure Ω) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ f P : E → ℝ, MemLp f 2 (volume.restrict Ω) →
        ProjectionWeak.IsH01Poisson Ω f P → MemW2 P (Ω ∩ U) ∧
        ∀ (w : DeGiorgi.MemW1pWitness 2 P (Ω ∩ U))
          (wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) (Ω ∩ U)),
          w22Size w wd ≤ C*l2Size Ω f := by
  by_cases hxi : x ∈ Ω
  · exact original_interior_H2_patch_norm hΩ hb hxi
  · have hxb : x ∈ frontier Ω := by
      rw [frontier,hΩ.interior_eq]
      exact ⟨hx,hxi⟩
    obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hbase,he,hdom⟩ := hgraph x hxb
    obtain ⟨U,hU,hxU,C,hC,hreg⟩ := finite_C4_original_boundary_H2_patch_norm e a
      hΩ hb hW hI hψ hc hbase hdom
    exact ⟨U,hU,he ▸ hxU,C,hC,hreg⟩

/-- The actual bounded finite-C4 Dirichlet problem has a global H2 estimate
for every L2 source. No second-derivative premise or auxiliary representative
is required; the bound holds for all genuine witnesses of the same solution. -/
theorem finite_C4_poisson_global_H2_norm {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ∃ C : ℝ, 0 < C ∧ ∀ f P : E → ℝ, MemLp f 2 (volume.restrict Ω) →
      ProjectionWeak.IsH01Poisson Ω f P → MemW2 P Ω ∧
      ∀ (w : DeGiorgi.MemW1pWitness 2 P Ω)
        (wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) Ω),
        w22Size w wd ≤ C*l2Size Ω f := by
  classical
  choose U hU hxU C hC hreg using (fun x : closure Ω =>
    finite_C4_physical_H2_patch_norm_at hΩ hb hgraph x.property)
  have hcover : closure Ω ⊆ ⋃ x : closure Ω,U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hb.isCompact_closure.elim_finite_subcover U hU hcover
  have hcov : Ω ⊆ ⋃ i : s,U i.val := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (subset_closure hx))
    obtain ⟨his,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,his⟩,hxi⟩
  have hsum : 0 ≤ ∑ i : s,C i.val := Finset.sum_nonneg (fun i _ => (hC i.val).le)
  refine ⟨(∑ i : s,C i.val)+1,by linarith,?_⟩
  intro f P hf hP
  have hpatch (i : s) := hreg i.val f P hf hP
  refine ⟨MemW2.finite_open_cover hΩ (fun i : s => U i.val)
    (fun i => hU i.val) hcov (fun i => (hpatch i).1),?_⟩
  intro w wd
  apply (w22Size_finite_open_cover hΩ (fun i : s => U i.val)
    (fun i => hU i.val) hcov w wd).trans
  calc
    _ ≤ ∑ i : s,C i.val*l2Size Ω f := Finset.sum_le_sum (fun i _ =>
      (hpatch i).2 (w.restrict (hΩ.inter (hU i.val)) inter_subset_left)
        (fun j => (wd j).restrict (hΩ.inter (hU i.val)) inter_subset_left))
    _ = (∑ i : s,C i.val)*l2Size Ω f := by rw [Finset.sum_mul]
    _ ≤ ((∑ i : s,C i.val)+1)*l2Size Ω f := by nlinarith [l2Size_nonneg Ω f]

/-- The same actual global H2 estimate in the bounded-source form needed
for continuous forcing and parameter differences. -/
theorem finite_C4_poisson_global_H2_source_bound {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ∃ C : ℝ, 0 < C ∧ ∀ f P : E → ℝ, MemLp f 2 (volume.restrict Ω) →
      ProjectionWeak.IsH01Poisson Ω f P → MemW2 P Ω ∧
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ Ω, |f x| ≤ M) →
      ∀ (w : DeGiorgi.MemW1pWitness 2 P Ω)
        (wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) Ω),
        w22Size w wd ≤ C*M := by
  obtain ⟨A,hA,hAb⟩ := finite_C4_poisson_global_H2_norm hΩ hb hgraph
  obtain ⟨B,hB,hBb⟩ := ProjectionWeak.bounded_domain_uniform_l2Size_le hΩ hb
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro f P hf hP
  obtain ⟨hreg,hnorm⟩ := hAb f P hf hP
  refine ⟨hreg,?_⟩
  intro M hM hbound w wd
  exact (hnorm w wd).trans ((mul_le_mul_of_nonneg_left (hBb f hf M hM hbound) hA.le).trans_eq (by ring))

end RadialPower.ProjectionBoundaryGeometry
