import PaperC2GaussAtlas
import AllPathSourceRobinDomainFunctional

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Function MeasureTheory PlanarPDE
open PlanarPDE.AllPathSourceRobin PlanarPDE.NormalizedBoundary
open scoped Topology ContDiff Interval
namespace PlanarArxiv.BoundaryFlux
local notation "V" => EuclideanSpace ℝ (Fin 2)
/-- Nonnegative outward flux in each actual C2 graph chart. -/
def GraphOutwardNonnegative (Ω : Set V) (F : V→V) : Prop :=
  ∀ A : BoundaryGaussChart Ω, ∀ s∈Icc A.left A.right, 0 ≤ A.boundaryFluxIntegrand F s

theorem C2_exists_monotone_boundary_gauss_functional (D : Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃ Γ : BoundaryGaussFunctional D,
      ∀ F : V→V, ContinuousOn F (frontier D.region) →
        GraphOutwardNonnegative D.region F → 0 ≤ Γ.flux F := by
  classical
  obtain ⟨N,A,O,hO,hDO,w,hw,hcompact,hpos,hs0,hs,hsum⟩ :=
    C2_actual_finite_gauss_atlas_partition D hg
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
    gauss := ?_ },?_⟩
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
  · intro F _hF hFn
    change 0 ≤ Γ F
    dsimp only [Γ]
    apply Finset.sum_nonneg
    intro i _hi
    rw [(A i).boundaryFlux_eq_integral]
    apply intervalIntegral.integral_nonneg (A i).left_lt_right.le
    intro t ht
    have hh := mul_nonneg (hpos (some i) ((A i).chart (t,0))) (hFn (A i) t ht)
    simp only [BoundaryGaussChart.boundaryFluxIntegrand,map_smul,PiLp.smul_apply,smul_eq_mul] at hh ⊢
    nlinarith only [hh]

theorem C2_exists_actual_boundary_gauss_functional (D : Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    Nonempty (BoundaryGaussFunctional D) := by
  obtain ⟨Γ,_⟩ := C2_exists_monotone_boundary_gauss_functional D hg
  exact ⟨Γ⟩

end PlanarArxiv.BoundaryFlux
