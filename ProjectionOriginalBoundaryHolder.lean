import ProjectionClassicalReturnEstimate
import ProjectionRigidClassicalEstimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory Metric
open scoped Topology
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Actual quantitative C2 Holder regularity in the original coordinates at
an arbitrarily oriented finite-C4 boundary chart. The patch, compact forcing
set and constant precede the original source and solution. -/
theorem finite_C4_original_boundary_actual_holder
    (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω W : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hW : IsOpen W)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ W)
    (hgraph : ∀ y ∈ W,Rigid.chart e a y ∈ Ω ↔ ψ (y 0) < y 1)
    {q : ℝ} (hq : 2 < q) :
    ∃ U : Set E,IsOpen U ∧
      Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) ∈ U ∧
      UniqueDiffOn ℝ (closure Ω ∩ U) ∧
    ∃ K : Set E,IsCompact K ∧ ∃ C : ℝ,0 < C ∧
      ∀ f P : E → ℝ,ContDiff ℝ 2 f → ∀ M : ℝ,0 ≤ M →
        (∀ y ∈ K,∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M) →
        ProjectionWeak.IsH01Poisson Ω f P → ∀ hw : DeGiorgi.MemW1pWitness 2 P Ω,
        ∃ v : E → ℝ,Continuous v ∧ (v =ᵐ[volume.restrict (Ω ∩ U)] P) ∧
          ActualC2HolderBound (1-2/q) (closure Ω ∩ U) v (C*(M+w12Size hw)) := by
  obtain ⟨s,_hs,_hsI,χ,hχ,_hχc,_heq,heqc,R,_hR,hlocal,r,hr,hrR,K,hK,_hKe,C,hC,hCb⟩ :=
    Rigid.rigid_finite_C4_classical_energy_bound e a hΩ hΩb hW hI hψ hc hbase hgraph hq
  let c0 := coordinatesToPlane (c,0)
  have hc0 : 0 ≤ c0 1 := le_rfl
  let hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  let T := orientedGraphChart e a hχ1
  have hχ3 : ContDiff ℝ 3 χ := hχ.of_le (by norm_num)
  have hT : ContDiff ℝ 3 T := (Rigid.chart_contDiff e a).comp (euclideanGraphLift_contDiff hχ3)
  have hTi : ContDiff ℝ 3 T.symm := (euclideanGraphFlatten_contDiff hχ3).comp (Rigid.chart_symm_contDiff e a)
  have hdom : ∀ x ∈ ball c0 R,T x ∈ Ω ↔ 0 < x 1 := hlocal
  have hcenter : T c0 = Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) := by
    apply congrArg (Rigid.chart e a)
    ext i
    fin_cases i
    · rfl
    · change 0+χ c = 0+ψ c
      rw [heqc]
  let U := T '' ball c0 r
  have hU : IsOpen U := T.isOpenMap _ isOpen_ball
  obtain ⟨huniq,D,hD,hDb⟩ := classical_domain_patch_return_uniform T hT hTi hc0 hr hrR hdom hq
  refine ⟨U,hU,⟨c0,mem_ball_self hr,hcenter⟩,huniq,K,hK,D*C,by positivity,?_⟩
  intro f P hf M hM hfjet hP hw
  obtain ⟨v,hv,hva,hvb⟩ := hCb f P hf M hM hfjet hP hw
  have hw0 := w12Size_nonneg hw
  have hN : 0 ≤ C*(M+w12Size hw) := by positivity
  have hb := hDb v _ hN hvb
  have hset : T '' (ball c0 r ∩ HalfPlane) = Ω ∩ U := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(hdom x (ball_subset_ball hrR.le hx.1)).mpr hx.2,⟨x,hx.1,rfl⟩⟩
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨x,⟨hx,(hdom x (ball_subset_ball hrR.le hx)).mp hy⟩,rfl⟩
  have hae : (v ∘ T.symm) =ᵐ[volume.restrict (Ω ∩ U)] P := by
    rw [← hset]
    exact classical_return_ae T (orientedGraphChart_measurePreserving e a hχ1) hva
  refine ⟨v ∘ T.symm,hv.comp T.symm.continuous,hae,?_⟩
  simpa only [mul_assoc] using hb

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
