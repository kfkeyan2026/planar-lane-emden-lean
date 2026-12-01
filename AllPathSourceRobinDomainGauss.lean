import AllPathSourceRobinLocalizedGauss
import AllPathSourceRobinPartitionIntegration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The whole-domain estimate is derived from actual graph charts, actual
measure-preserving flattenings, and a smooth partition near the closed domain.
No boundary Gauss identity or boundary measure is an input. -/
theorem actual_domain_divergence_bound (D : Domain)
    (hg : ∀ x∈frontier D.region,C4GraphBoundaryAt D.region x) :
    ∃ C : ℝ,0<C ∧ ∀ {F : V → V},
      ContinuousOn F (closure D.region) → ContDiffOn ℝ 1 F D.region →
      IntegrableOn (planarDivergence F) D.region →
      ∀ {B : ℝ},0≤B → (∀ x∈frontier D.region,‖F x‖≤B) →
      |∫ x in D.region,planarDivergence F x|≤C*B := by
  classical
  obtain ⟨N,A,O,hO,hDO,w,hw,hcompact,hpos,hs0,hs,hsum⟩ :=
    actual_finite_gauss_atlas_partition D hg
  choose C hCpos hCb using fun i => (A i).boundaryFlux_bound
  have hw1 (i) : ContDiff ℝ 1 (w i) := (hw i).of_le (by norm_num)
  let Ctotal := 1+∑ i,C i
  have hCt : 0<Ctotal := by
    have hh : 0≤∑ i,C i := Finset.sum_nonneg fun i _ => (hCpos i).le
    dsimp [Ctotal]
    linarith
  refine ⟨Ctotal,hCt,?_⟩
  intro F hFc hF1 hi B hB hFB
  have hFd (x) (hx : x∈D.region) : DifferentiableAt ℝ F x :=
    ((hF1 x hx).contDiffAt (D.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  obtain ⟨hwi,heq⟩ := partition_divergence_integral D hO hDO hw1 hsum hFc hFd hi
  have hz := (interior_weighted_divergence_integral_zero D.isOpen
    (hw1 none) (hcompact none) hs0 hF1).2
  have hb (i : Fin N) :
      |∫ x in D.region,planarDivergence (fun y => w (some i) y • F y) x| ≤ C i*B := by
    have hloc := (A i).localized_physical_gauss (F := fun y => w (some i) y • F y) D.isOpen
      ((hw1 (some i)).continuous.continuousOn.smul hFc)
      (fun x hx => ((hw1 (some i)).differentiable one_ne_zero x).smul (hFd x hx))
      (hwi (some i)) ((tsupport_smul_subset_left _ _).trans (hs i))
    rw [hloc]
    apply hCb i hB
    intro x hx
    have hle : w (some i) x≤1 := by
      rw [←hsum x (hDO (frontier_subset_closure hx))]
      exact Finset.single_le_sum (fun j _ => hpos j x) (Finset.mem_univ _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hpos _ _)]
    exact (mul_le_mul_of_nonneg_left (hFB x hx) (hpos _ _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hle hB)
  rw [heq,Fintype.sum_option,hz,zero_add]
  calc
    _ ≤ ∑ i, |∫ x in D.region,planarDivergence (fun y => w (some i) y • F y) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,C i*B := Finset.sum_le_sum fun i _ => hb i
    _ = (∑ i,C i)*B := (Finset.sum_mul _ _ _).symm
    _ ≤ Ctotal*B := by dsimp [Ctotal]; nlinarith

end PlanarPDE.AllPathSourceRobin
