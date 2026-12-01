import ProjectionClassicalDomainPatch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- An actual arbitrary oriented finite-C4 boundary graph and genuine all-H01
Poisson solution produce a classical C2 representative on the original closed
domain, with pointwise zero boundary values. The patch is fixed before f/P.
Neither transformed regularity nor boundary values are extra assumptions. -/
theorem finite_C4_original_boundary_classical_patch
    (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω W : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hW : IsOpen W)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ W)
    (hgraph : ∀ y ∈ W, Rigid.chart e a y ∈ Ω ↔ ψ (y 0) < y 1) :
    ∃ U : Set V, IsOpen U ∧
      Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) ∈ U ∧
      UniqueDiffOn ℝ (closure Ω ∩ U) ∧
      ∀ f P : V → ℝ, ContDiff ℝ 2 f → ProjectionWeak.IsH01Poisson Ω f P →
        ∃ v : V → ℝ, Continuous v ∧
          ContDiffOn ℝ 2 v (closure Ω ∩ U) ∧
          (v =ᵐ[volume.restrict (Ω ∩ U)] P) ∧
          EqOn v (fun _ => 0) (frontier Ω ∩ U) := by
  classical
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,hall⟩ :=
    Rigid.rigid_finite_C4_uniform_localized_H4 e a hΩ hΩb hW hI hψ hc hbase hgraph
  let c0 := coordinatesToPlane (c,0)
  have hc0 : 0 ≤ c0 1 := le_rfl
  let hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  let T := orientedGraphChart e a hχ1
  have hTc := orientedGraphChart_contDiff e a (hχ.of_le (show (2 : ℕ∞ω) ≤ 4 by norm_num))
  have hdom : ∀ x ∈ ball c0 R, T x ∈ Ω ↔ 0 < x 1 := hlocal
  have hcenter : T c0 = Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) := by
    apply congrArg (Rigid.chart e a)
    ext i
    fin_cases i
    · rfl
    · change 0+χ c = 0+ψ c
      rw [heqc]
  let U := T '' ball c0 r
  have hu : IsOpen U := T.isOpenMap _ isOpen_ball
  have hbaseU : Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) ∈ U := by
    exact ⟨c0,mem_ball_self hr,hcenter⟩
  have huniq : UniqueDiffOn ℝ (closure Ω ∩ U) := by
    have hh := classical_original_patch T hTc.1 hTc.2
      (orientedGraphChart_measurePreserving e a hχ1) hΩ hc0 hr hrR hdom
      (v := fun _ => 0) (P := fun _ => 0) continuous_const contDiffOn_const
      (Eventually.of_forall fun _ => rfl) (fun _ _ => rfl)
    exact hh.2.2.2.2.1
  refine ⟨U,hu,hbaseU,huniq,?_⟩
  intro f P hf hP
  obtain ⟨hpoisson,hagree,w,hw2,hw3⟩ := hall f P hf hP
  let S := euclideanGraphLift χ ⁻¹' ((Rigid.chart e a) ⁻¹' Ω)
  let z : V → ℝ := fun x => η x*S.indicator (P ∘ T) x
  have hz0 : DeGiorgi.MemH01 z UpperHalfPlane := hpoisson.2.1
  let wd (i : Fin 2) := (hw2 i).choose
  let wdd (i j : Fin 2) := (hw3 i (wd i) j).choose
  let wddd (i j k : Fin 2) := ((hw3 i (wd i) j).choose_spec k).someWitness
  have hsupport : z =ᵐ[volume.restrict UpperHalfPlane] (tsupport η).indicator z := by
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport η
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
  obtain ⟨v,hv,ha,hv2,hz⟩ := compactH4_exists_classical_zero_trace hηc hz0 w wd wdd wddd
    hsupport hc0 hr
  have hae : v =ᵐ[volume.restrict (ball c0 r ∩ UpperHalfPlane)] P ∘ T :=
    ha.trans (hagree.aeEq_restrict (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).measurableSet)
  have hout := classical_original_patch T hTc.1 hTc.2
    (orientedGraphChart_measurePreserving e a hχ1) hΩ hc0 hr hrR hdom hv hv2 hae hz
  exact ⟨v ∘ T.symm,hout.1,hout.2.1,hout.2.2.1,hout.2.2.2.1⟩

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
