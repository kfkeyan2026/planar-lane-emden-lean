import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped BigOperators
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- A finite collection of actual local sup and Hölder estimates gives one
global estimate on a compact set. The constant depends only on the cover and
its constants, and is fixed before the function and data size. The proof uses
a genuine Lebesgue number, not a global estimate assumption. -/
theorem compact_finite_local_holder_bound
    {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι]
    {S : Set X} (hS : IsCompact S) (U : ι → Set X) (hU : ∀ i,IsOpen (U i))
    (hcover : S⊆⋃ i,U i) (A : ι → ℝ) {α : ℝ} (hα : 0≤α) :
    ∃ C : ℝ,0<C ∧ ∀ {E : Type*} [NormedAddCommGroup E] (F : X → E)
      (M : ℝ),0≤M →
      (∀ i,∀ x∈S∩U i,‖F x‖≤A i*M) →
      (∀ i,∀ x∈S∩U i,∀ y∈S∩U i,‖F x-F y‖≤A i*M*dist x y^α) →
      (∀ x∈S,‖F x‖≤C*M) ∧
      ∀ x∈S,∀ y∈S,‖F x-F y‖≤C*M*dist x y^α := by
  classical
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric hS hU hcover
  let L : ℝ := 1+∑ i : ι,|A i|
  have hsum : 0≤∑ i : ι,|A i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hL : 0<L := by dsimp [L]; linarith
  have hAL (i : ι) : A i≤L := by
    have hh := Finset.single_le_sum (f := fun i : ι => |A i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [L]
    linarith [le_abs_self (A i)]
  have hdα : 0<δ^α := Real.rpow_pos_of_pos hδ _
  let C : ℝ := L+2*L/(δ^α)
  have hCL : L≤C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  have hC : 0<C := hL.trans_le hCL
  have hCδ : 2*L≤C*(δ^α) := by
    dsimp [C]
    rw [add_mul,div_mul_cancel₀ _ hdα.ne']
    nlinarith [mul_nonneg hL.le hdα.le]
  refine ⟨C,hC,?_⟩
  intro E _ F M hM hs hh
  have hsup (x : X) (hx : x∈S) : ‖F x‖≤L*M := by
    obtain ⟨i,hi⟩ := hLeb x hx
    exact (hs i x ⟨hx,hi (mem_ball_self hδ)⟩).trans
      (mul_le_mul_of_nonneg_right (hAL i) hM)
  refine ⟨fun x hx => (hsup x hx).trans (mul_le_mul_of_nonneg_right hCL hM),?_⟩
  intro x hx y hy
  have hp : 0≤dist x y^α := Real.rpow_nonneg dist_nonneg _
  by_cases hnear : dist x y<δ
  · obtain ⟨i,hi⟩ := hLeb x hx
    have hyU : y∈U i := hi (by simpa only [mem_ball,dist_comm] using hnear)
    exact (hh i x ⟨hx,hi (mem_ball_self hδ)⟩ y ⟨hy,hyU⟩).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((hAL i).trans hCL) hM) hp)
  · have hfar : δ≤dist x y := le_of_not_gt hnear
    have hpow : δ^α≤dist x y^α := Real.rpow_le_rpow hδ.le hfar hα
    calc
      ‖F x-F y‖ ≤ ‖F x‖+‖F y‖ := norm_sub_le _ _
      _ ≤ L*M+L*M := add_le_add (hsup x hx) (hsup y hy)
      _ = (2*L)*M := by ring
      _ ≤ (C*(δ^α))*M := mul_le_mul_of_nonneg_right hCδ hM
      _ ≤ (C*(dist x y^α))*M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hC.le) hM
      _ = C*M*dist x y^α := by ring

/-- Arbitrary open covers reduce to finitely many actual patches by
compactness, before selecting the function or its data size. -/
theorem compact_local_holder_bound
    {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    {S : Set X} (hS : IsCompact S) (U : ι → Set X) (hU : ∀ i,IsOpen (U i))
    (hcover : S⊆⋃ i,U i) (A : ι → ℝ) {α : ℝ} (hα : 0≤α) :
    ∃ C : ℝ,0<C ∧ ∀ {E : Type*} [NormedAddCommGroup E] (F : X → E)
      (M : ℝ),0≤M →
      (∀ i,∀ x∈S∩U i,‖F x‖≤A i*M) →
      (∀ i,∀ x∈S∩U i,∀ y∈S∩U i,‖F x-F y‖≤A i*M*dist x y^α) →
      (∀ x∈S,‖F x‖≤C*M) ∧
      ∀ x∈S,∀ y∈S,‖F x-F y‖≤C*M*dist x y^α := by
  classical
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover U hU hcover
  have hc : S⊆⋃ i : {i // i∈t}, U i.val := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hit,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hxi⟩
  obtain ⟨C,hC,hb⟩ := compact_finite_local_holder_bound hS
    (fun i : {i // i∈t} => U i.val) (fun i => hU i.val) hc
    (fun i => A i.val) hα
  refine ⟨C,hC,?_⟩
  intro E _ F M hM hs hh
  exact hb F M hM (fun i => hs i.val) (fun i => hh i.val)

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
