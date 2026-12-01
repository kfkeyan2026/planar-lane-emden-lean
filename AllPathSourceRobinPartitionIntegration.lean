import AllPathSourceRobinPartitionCalculus

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace PlanarPDE.AllPathSourceRobin
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem planar_divergence_smul {w : V → ℝ} {F : V → V} {x : V}
    (hw : DifferentiableAt ℝ w x) (hF : DifferentiableAt ℝ F x) :
    planarDivergence (fun y => w y • F y) x =
      fderiv ℝ w x (F x)+w x*planarDivergence F x := by
  have hd : HasFDerivAt (fun y => w y • F y)
      (w x • fderiv ℝ F x+(fderiv ℝ w x).smulRight (F x)) x := by
    convert! hw.hasFDerivAt.smul hF.hasFDerivAt using 1
  have hv : F x = (F x 0) • EuclideanSpace.single 0 1 +
      (F x 1) • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  have hdw : fderiv ℝ w x (F x) =
      F x 0*fderiv ℝ w x (EuclideanSpace.single 0 1)+
      F x 1*fderiv ℝ w x (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,smul_eq_mul]
  rw [planarDivergence,hd.fderiv,hdw]
  change w x*(fderiv ℝ F x (EuclideanSpace.single 0 1)) 0+
      fderiv ℝ w x (EuclideanSpace.single 0 1)*F x 0+
    (w x*(fderiv ℝ F x (EuclideanSpace.single 1 1)) 1+
      fderiv ℝ w x (EuclideanSpace.single 1 1)*F x 1) = _
  dsimp [planarDivergence]
  ring

/-- Integrability of the weighted divergence uses only the total original
divergence and continuous boundary values, not integrability of each partial. -/
theorem weighted_divergence_integrable (D : Domain) {w : V → ℝ}
    (hw : ContDiff ℝ 1 w) {F : V → V}
    (hFc : ContinuousOn F (closure D.region))
    (hFd : ∀ x ∈ D.region,DifferentiableAt ℝ F x)
    (hi : IntegrableOn (planarDivergence F) D.region) :
    IntegrableOn (planarDivergence (fun y => w y • F y)) D.region := by
  have hc : ContinuousOn (fun x => fderiv ℝ w x (F x)) (closure D.region) :=
    (hw.continuous_fderiv one_ne_zero).continuousOn.clm_apply hFc
  have hci : IntegrableOn (fun x => fderiv ℝ w x (F x)) D.region :=
    (hc.integrableOn_compact D.compact).mono_set subset_closure
  obtain ⟨C,hC⟩ := D.compact.exists_bound_of_continuousOn hw.continuous.continuousOn
  have hwi : IntegrableOn (fun x => w x*planarDivergence F x) D.region :=
    hi.bdd_mul hw.continuous.aestronglyMeasurable
      ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))
  apply (hci.add hwi).congr
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact (planar_divergence_smul (hw.differentiable one_ne_zero x) (hFd x hx)).symm

theorem partition_divergence_integral (D : Domain) {ι : Type*} [Fintype ι]
    {O : Set V} (hO : IsOpen O) (hDO : closure D.region ⊆ O)
    {w : ι → V → ℝ} (hw : ∀ i, ContDiff ℝ 1 (w i))
    (hsum : ∀ x ∈ O,∑ i,w i x=1) {F : V → V}
    (hFc : ContinuousOn F (closure D.region))
    (hFd : ∀ x ∈ D.region,DifferentiableAt ℝ F x)
    (hi : IntegrableOn (planarDivergence F) D.region) :
    (∀ i,IntegrableOn (planarDivergence (fun y => w i y • F y)) D.region) ∧
      (∫ x in D.region,planarDivergence F x) =
        ∑ i,∫ x in D.region,planarDivergence (fun y => w i y • F y) x := by
  classical
  have hwI (i : ι) := weighted_divergence_integrable D (hw i) hFc hFd hi
  refine ⟨hwI,?_⟩
  rw [←integral_finsetSum _ (fun i _ => hwI i)]
  apply setIntegral_congr_fun D.isOpen.measurableSet
  intro x hx
  exact (partition_divergence_sum hO hw hsum (hDO (subset_closure hx)) (hFd x hx)).symm

end PlanarPDE.AllPathSourceRobin
