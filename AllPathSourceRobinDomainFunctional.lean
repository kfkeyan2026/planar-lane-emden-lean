import AllPathSourceRobinDomainGauss
import AllPathSourceRobinBoundaryFluxLinearity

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

/-- A boundary functional selected from actual local graph flux integrals.
Its continuity is in the uniform norm of the actual boundary values; the
Gauss identity applies to fields that are only continuous at the boundary. -/
structure BoundaryGaussFunctional (D : Domain) where
  flux : (V → V) → ℝ
  constant : ℝ
  positive : 0<constant
  congr : ∀ {F G : V → V},EqOn F G (frontier D.region) → flux F=flux G
  sub : ∀ {F G : V → V},ContinuousOn F (frontier D.region) →
    ContinuousOn G (frontier D.region) →
    flux (fun x => F x-G x)=flux F-flux G
  smul : ∀ (c : ℝ) (F : V → V),flux (fun x => c • F x)=c*flux F
  bound : ∀ {F : V → V} {B : ℝ},0≤B →
    (∀ x∈frontier D.region,‖F x‖≤B) → |flux F|≤constant*B
  gauss : ∀ {F : V → V},ContinuousOn F (closure D.region) →
    ContDiffOn ℝ 1 F D.region → IntegrableOn (planarDivergence F) D.region →
    (∫ x in D.region,planarDivergence F x)=flux F

theorem exists_actual_boundary_gauss_functional (D : Domain)
    (hg : ∀ x∈frontier D.region,C4GraphBoundaryAt D.region x) :
    Nonempty (BoundaryGaussFunctional D) := by
  classical
  obtain ⟨N,A,O,hO,hDO,w,hw,hcompact,hpos,hs0,hs,hsum⟩ :=
    actual_finite_gauss_atlas_partition D hg
  choose C hCpos hCb using fun i => (A i).boundaryFlux_bound
  have hw1 (i) : ContDiff ℝ 1 (w i) := (hw i).of_le (by norm_num)
  let Γ : (V → V) → ℝ := fun F => ∑ i,(A i).boundaryFlux (fun x => w (some i) x • F x)
  let Ctotal := 1+∑ i,C i
  have hCt : 0<Ctotal := by
    have hh : 0≤∑ i,C i := Finset.sum_nonneg fun i _ => (hCpos i).le
    dsimp [Ctotal]
    linarith
  refine ⟨{
    flux := Γ
    constant := Ctotal
    positive := hCt
    congr := ?_
    sub := ?_
    smul := ?_
    bound := ?_
    gauss := ?_ }⟩
  · intro F G he
    apply Finset.sum_congr rfl
    intro i _hi
    apply (A i).boundaryFlux_congr
    intro x hx
    dsimp only
    rw [he hx]
  · intro F G hF hG
    dsimp [Γ]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    have he : (fun x => w (some i) x • (F x-G x)) =
        (fun x => w (some i) x • F x-w (some i) x • G x) := by
      funext x
      exact smul_sub _ _ _
    rw [he]
    exact (A i).boundaryFlux_sub
      ((hw1 (some i)).continuous.continuousOn.smul hF)
      ((hw1 (some i)).continuous.continuousOn.smul hG)
  · intro c F
    dsimp [Γ]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    have he : (fun x => w (some i) x • c • F x) =
        fun x => c • (w (some i) x • F x) := by
      funext x
      exact smul_comm _ _ _
    rw [he,(A i).boundaryFlux_smul]
  · intro F B hB hFB
    have hb (i : Fin N) : |(A i).boundaryFlux (fun x => w (some i) x • F x)|≤C i*B := by
      apply hCb i hB
      intro x hx
      have hle : w (some i) x≤1 := by
        rw [←hsum x (hDO (frontier_subset_closure hx))]
        exact Finset.single_le_sum (fun j _ => hpos j x) (Finset.mem_univ _)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hpos _ _)]
      exact (mul_le_mul_of_nonneg_left (hFB x hx) (hpos _ _)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hle hB)
    calc
      |Γ F| ≤ ∑ i,|(A i).boundaryFlux (fun x => w (some i) x • F x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i,C i*B := Finset.sum_le_sum fun i _ => hb i
      _ = (∑ i,C i)*B := (Finset.sum_mul _ _ _).symm
      _ ≤ Ctotal*B := by dsimp [Ctotal]; nlinarith
  · intro F hFc hF1 hi
    have hFd (x) (hx : x∈D.region) : DifferentiableAt ℝ F x :=
      ((hF1 x hx).contDiffAt (D.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    obtain ⟨hwi,heq⟩ := partition_divergence_integral D hO hDO hw1 hsum hFc hFd hi
    have hz := (interior_weighted_divergence_integral_zero D.isOpen
      (hw1 none) (hcompact none) hs0 hF1).2
    rw [heq,Fintype.sum_option,hz,zero_add]
    apply Finset.sum_congr rfl
    intro i _hi
    exact (A i).localized_physical_gauss (F := fun y => w (some i) y • F y) D.isOpen
      ((hw1 (some i)).continuous.continuousOn.smul hFc)
      (fun x hx => ((hw1 (some i)).differentiable one_ne_zero x).smul (hFd x hx))
      (hwi (some i)) ((tsupport_smul_subset_left _ _).trans (hs i))

namespace BoundaryGaussFunctional
variable {D : Domain} (Γ : BoundaryGaussFunctional D)

theorem difference_bound {F G : V → V} {B : ℝ}
    (hF : ContinuousOn F (frontier D.region)) (hG : ContinuousOn G (frontier D.region))
    (hB : 0≤B) (he : ∀ x∈frontier D.region,‖F x-G x‖≤B) :
    |Γ.flux F-Γ.flux G|≤Γ.constant*B := by
  rw [←Γ.sub hF hG]
  exact Γ.bound hB he

theorem flux_eq_of_eventuallyEq_near_boundary {F G : V → V}
    (he : ∀ x∈frontier D.region,F =ᶠ[𝓝 x] G) : Γ.flux F=Γ.flux G :=
  Γ.congr (fun x hx => (he x hx).eq_of_nhds)

end BoundaryGaussFunctional
end PlanarPDE.AllPathSourceRobin
