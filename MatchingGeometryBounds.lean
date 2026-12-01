import MatchingConfiguration
import MatchingC1Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace RadialPower.Matching
open C1Algebra
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem compact_scalar_C1_family {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} (hK : IsCompact K)
    (F : ι → X → ℝ) (hF : ∀ i, ∀ x∈K, ContDiffAt ℝ 1 (F i) x) :
    ∃ C : ℝ,0<C ∧ ∀ i, ∀ x∈K, BoundAt (F i) x C := by
  classical
  have hbounds : ∀ i, ∃ A B : ℝ,
      (∀ x∈K, |F i x|≤A) ∧ (∀ x∈K, ‖fderiv ℝ (F i) x‖≤B) := by
    intro i
    obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
      (show ContinuousOn (F i) K from fun x hx => (hF i x hx).continuousAt.continuousWithinAt)
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
      (show ContinuousOn (fderiv ℝ (F i)) K from fun x hx =>
        ((hF i x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt)
    exact ⟨A,B,by simpa only [Real.norm_eq_abs] using hA,hB⟩
  choose A B hA hB using hbounds
  let C := 1+∑ i, (|A i|+|B i|)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro i x hx
  have hi : |A i|+|B i|≤∑ j, (|A j|+|B j|) :=
    Finset.single_le_sum (f := fun j => |A j|+|B j|)
      (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  exact ⟨(hF i x hx).differentiableAt (by norm_num),
    (hA i x hx).trans (by dsimp [C]; linarith [le_abs_self (A i),abs_nonneg (B i)]),
    (hB i x hx).trans (by dsimp [C]; linarith [le_abs_self (B i),abs_nonneg (A i)])⟩

/-- True geometry values and full joint configuration/state derivatives share
one bound on a compact configuration set, for every state without restriction. -/
theorem geometry_joint_uniform_C1 {n : ℕ} {R : Plane → ℝ} {G : Plane → Plane → ℝ}
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hR : ∀ ξ∈K, ∀ i, ContDiffAt ℝ 1 R (ξ i))
    (hG : ∀ ξ∈K, ∀ i j, i≠j →
      ContDiffAt ℝ 1 (fun z : Plane×Plane => G z.1 z.2) (ξ i,ξ j)) :
    ∃ M : ℝ,0<M ∧ ∀ ξ∈K, ∀ z : Fin n → ℝ×ℝ,
      (∀ i, ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ) => R (w.1 i)) (ξ,z) ∧
        BoundAt (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ) => R (w.1 i)) (ξ,z) M) ∧
      (∀ i j, i≠j →
        ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ) => G (w.1 i) (w.1 j)) (ξ,z) ∧
        BoundAt (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ) => G (w.1 i) (w.1 j)) (ξ,z) M) := by
  classical
  have hr : ∀ i, ∀ ξ∈K, ContDiffAt ℝ 1 (fun η : Fin n → Plane => R (η i)) ξ := by
    intro i ξ hξ
    exact (hR ξ hξ i).comp ξ (contDiffAt_apply ℝ Plane i ξ)
  let J := {ij : Fin n×Fin n // ij.1≠ij.2}
  have hg : ∀ ij : J, ∀ ξ∈K,
      ContDiffAt ℝ 1 (fun η : Fin n → Plane => G (η ij.1.1) (η ij.1.2)) ξ := by
    intro ij ξ hξ
    exact (hG ξ hξ ij.1.1 ij.1.2 ij.2).comp ξ
      ((contDiffAt_apply ℝ Plane ij.1.1 ξ).prodMk (contDiffAt_apply ℝ Plane ij.1.2 ξ))
  obtain ⟨A,hA,hAb⟩ := compact_scalar_C1_family hK (fun i η => R (η i)) hr
  obtain ⟨B,hB,hBb⟩ := compact_scalar_C1_family hK
    (fun (ij : J) (η : Fin n → Plane) => G (η ij.1.1) (η ij.1.2)) hg
  let L := ContinuousLinearMap.fst ℝ (Fin n → Plane) (Fin n → ℝ×ℝ)
  have hL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    simpa [L] using norm_fst_le w
  refine ⟨A+B,by positivity,?_⟩
  intro ξ hξ z
  constructor
  · intro i
    have hb := boundAt_comp_clm L (x := (ξ,z)) (hAb i ξ hξ) hL
    have hc := (hr i ξ hξ).comp (ξ,z) L.contDiff.contDiffAt
    refine ⟨hc,hb.1,?_,?_⟩
    · exact hb.2.1.trans (le_add_of_nonneg_right hB.le)
    · exact hb.2.2.trans (le_add_of_nonneg_right hB.le)
  · intro i j hij
    let ij : J := ⟨(i,j),hij⟩
    have hb := boundAt_comp_clm L (x := (ξ,z)) (hBb ij ξ hξ) hL
    have hc := (hg ij ξ hξ).comp (ξ,z) L.contDiff.contDiffAt
    refine ⟨hc,hb.1,?_,?_⟩
    · exact hb.2.1.trans (le_add_of_nonneg_left hA.le)
    · exact hb.2.2.trans (le_add_of_nonneg_left hA.le)

end RadialPower.Matching
