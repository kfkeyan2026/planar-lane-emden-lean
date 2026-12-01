import SharpClosedDomainHessianCLM
import SharpPointwiseHolderCLM

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section
open Set Filter Metric
open scoped Topology NNReal ENNReal BigOperators ContDiff

namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actualC2HolderBound_jet_isBoundedHolder
    {α : ℝ≥0} {S : Set E} {v : E → ℝ} {A : ℝ}
    (hS : UniqueDiffOn ℝ S) (hA : 0 ≤ A)
    (hb : ActualC2HolderBound (α : ℝ) S v A)
    {n : ℕ} (hn : n ≤ 2) :
    IsBoundedHolder α (fun x : S => iteratedFDerivWithin ℝ n v S x) := by
  have hj := hb.iterated_jets hS
  have hh : HolderWith (Real.toNNReal A) α
      (fun x : S => iteratedFDerivWithin ℝ n v S x) := by
    intro x y
    rw [edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
    change ENNReal.ofReal
        (dist (iteratedFDerivWithin ℝ n v S x)
          (iteratedFDerivWithin ℝ n v S y)) ≤
      ENNReal.ofReal A * ENNReal.ofReal (dist x y ^ (α : ℝ))
    rw [← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    simpa only [dist_eq_norm, Subtype.dist_eq] using hj.2 x x.2 y y.2 n hn
  apply ENNReal.add_ne_top.mpr
  constructor
  · apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [eSupNormOn_le]
    intro x _
    exact ENNReal.ofReal_le_ofReal (hj.1 x x.2 n hn)
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top hh.eHolderNorm_le

/-- All three actual jets are bounded Holder-valued linear operators, and
their norms give one uniform bound on the usual value, gradient and Hessian
Holder quantities of the same family. -/
theorem exists_closedDomainJetsCLM_and_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ω : Set E} (hΩ : IsOpen Ω) (hUD : UniqueDiffOn ℝ (closure Ω))
    {α : ℝ≥0} (hα : 0 < α) (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X), EqOn (u (t • a)) (t • u a) (closure Ω))
    (hB : ∀ a : X, ∃ A : ℝ,
      0 ≤ A ∧ ActualC2HolderBound (α : ℝ) (closure Ω) (u a) A)
    (hvalue : ∀ x ∈ closure Ω, Continuous (fun a : X => u a x))
    (hfirst : ∀ x ∈ closure Ω, Continuous
      (fun a : X => iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x)) :
    ∃ T : ∀ j : Fin 3, X →L[ℝ]
        BoundedHolderSpace (X := closure Ω)
          (F := ContinuousMultilinearMap ℝ (fun _ : Fin j.val => E) ℝ) α,
      (∀ (j : Fin 3) (a : X) (x : closure Ω),
        T j a x = iteratedFDerivWithin ℝ j.val (u a) (closure Ω) x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ a : X,
        ActualC2HolderBound (α : ℝ) (closure Ω) (u a) (C * ‖a‖) := by
  classical
  have hC : ∀ a : X, ContDiffOn ℝ 2 (u a) (closure Ω) := by
    intro a
    obtain ⟨A, _, hA⟩ := hB a
    exact hA.1
  let L (j : Fin 3) : X →ₗ[ℝ]
      (closure Ω → ContinuousMultilinearMap ℝ (fun _ : Fin j.val => E) ℝ) :=
    { toFun := fun a x => iteratedFDerivWithin ℝ j.val (u a) (closure Ω) x
      map_add' := by
        intro a b
        funext x
        rw [iteratedFDerivWithin_congr (hadd a b) x.2 j.val]
        exact iteratedFDerivWithin_add_apply
          ((hC a x x.2).of_le (by exact_mod_cast (show j.val ≤ 2 by omega)))
          ((hC b x x.2).of_le (by exact_mod_cast (show j.val ≤ 2 by omega))) hUD x.2
      map_smul' := by
        intro t a
        funext x
        rw [iteratedFDerivWithin_congr (hsmul t a) x.2 j.val]
        exact iteratedFDerivWithin_const_smul_apply
          ((hC a x x.2).of_le (by exact_mod_cast (show j.val ≤ 2 by omega))) hUD x.2 }
  have hLB (j : Fin 3) (a : X) : IsBoundedHolder α (L j a) := by
    obtain ⟨A, hA, hb⟩ := hB a
    exact actualC2HolderBound_jet_isBoundedHolder hUD hA hb (by omega)
  have hzero (x : closure Ω) : Continuous
      (fun a : X => iteratedFDerivWithin ℝ 0 (u a) (closure Ω) x) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (hvalue x x.2).continuousAt) ε hε]
      with b hb
    simpa only [dist_iteratedFDerivWithin_zero] using hb
  obtain ⟨T₂, hT₂⟩ := exists_closedDomainHessianCLM_of_actualBound
    hΩ hUD hα u hadd hsmul hB (fun x hx => hfirst x (subset_closure hx))
  have hTs (j : Fin 3) :
      ∃ Tj : X →L[ℝ] BoundedHolderSpace (X := closure Ω)
          (F := ContinuousMultilinearMap ℝ (fun _ : Fin j.val => E) ℝ) α,
        ∀ (a : X) (x : closure Ω),
          Tj a x = iteratedFDerivWithin ℝ j.val (u a) (closure Ω) x := by
    fin_cases j
    · exact exists_boundedHolderCLM_of_pointwise (L 0) (hLB 0) hzero
    · exact exists_boundedHolderCLM_of_pointwise (L 1) (hLB 1)
        (fun x => hfirst x x.2)
    · exact ⟨T₂, hT₂⟩
  choose T hT using hTs
  let C : ℝ := 1 + ∑ j : Fin 3, ‖T j‖
  have hsum : 0 ≤ ∑ j : Fin 3, ‖T j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hCpos : 0 < C := by dsimp [C]; linarith
  have hTC (j : Fin 3) : ‖T j‖ ≤ C := by
    have hj : ‖T j‖ ≤ ∑ k : Fin 3, ‖T k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (T k)) (Finset.mem_univ j)
    dsimp [C]
    linarith
  have hnorm (j : Fin 3) (a : X) : ‖T j a‖ ≤ C * ‖a‖ :=
    ((T j).le_opNorm a).trans (mul_le_mul_of_nonneg_right (hTC j) (norm_nonneg a))
  have hsup (j : Fin 3) (a : X) (x : E) (hx : x ∈ closure Ω) :
      ‖iteratedFDerivWithin ℝ j.val (u a) (closure Ω) x‖ ≤ C * ‖a‖ := by
    rw [← hT j a ⟨x, hx⟩]
    exact (norm_boundedHolderSpace_apply_le (T j a) ⟨x, hx⟩).trans (hnorm j a)
  have hholder (j : Fin 3) (a : X) (x : E) (hx : x ∈ closure Ω)
      (y : E) (hy : y ∈ closure Ω) :
      ‖iteratedFDerivWithin ℝ j.val (u a) (closure Ω) x -
        iteratedFDerivWithin ℝ j.val (u a) (closure Ω) y‖ ≤
        C * ‖a‖ * dist x y ^ (α : ℝ) := by
    have hh := (boundedHolderSpace_holderWith (T j a)).dist_le ⟨x, hx⟩ ⟨y, hy⟩
    change dist (T j a ⟨x, hx⟩) (T j a ⟨y, hy⟩) ≤
      ‖T j a‖ * dist x y ^ (α : ℝ) at hh
    rw [hT j a ⟨x, hx⟩, hT j a ⟨y, hy⟩] at hh
    have hh' : ‖iteratedFDerivWithin ℝ j.val (u a) (closure Ω) x -
        iteratedFDerivWithin ℝ j.val (u a) (closure Ω) y‖ ≤
        ‖T j a‖ * dist x y ^ (α : ℝ) := by
      simpa only [dist_eq_norm] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right (hnorm j a)
      (Real.rpow_nonneg dist_nonneg _))
  refine ⟨T, hT, C, hCpos, ?_⟩
  intro a
  refine ⟨hC a, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_, hsup 2 a x hx⟩
    · simpa using hsup 0 a x hx
    · have h := hsup 1 a x hx
      change ‖iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x‖ ≤ C * ‖a‖ at h
      simpa only [norm_iteratedFDerivWithin_one (u a) (hUD x hx)] using h
  · intro x hx y hy
    refine ⟨?_, ?_, hholder 2 a x hx y hy⟩
    · have h := hholder 0 a x hx y hy
      change ‖iteratedFDerivWithin ℝ 0 (u a) (closure Ω) x -
        iteratedFDerivWithin ℝ 0 (u a) (closure Ω) y‖ ≤
        C * ‖a‖ * dist x y ^ (α : ℝ) at h
      simpa only [← dist_eq_norm, dist_iteratedFDerivWithin_zero] using h
    · have h := hholder 1 a x hx y hy
      change ‖iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x -
        iteratedFDerivWithin ℝ 1 (u a) (closure Ω) y‖ ≤
        C * ‖a‖ * dist x y ^ (α : ℝ) at h
      simpa only [← dist_eq_norm,
        dist_iteratedFDerivWithin_one (u a) (u a) (hUD x hx) (hUD y hy)] using h

theorem exists_uniform_actualC2HolderBound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ω : Set E} (hΩ : IsOpen Ω) (hUD : UniqueDiffOn ℝ (closure Ω))
    {α : ℝ≥0} (hα : 0 < α) (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X), EqOn (u (t • a)) (t • u a) (closure Ω))
    (hB : ∀ a : X, ∃ A : ℝ,
      0 ≤ A ∧ ActualC2HolderBound (α : ℝ) (closure Ω) (u a) A)
    (hvalue : ∀ x ∈ closure Ω, Continuous (fun a : X => u a x))
    (hfirst : ∀ x ∈ closure Ω, Continuous
      (fun a : X => iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : X,
      ActualC2HolderBound (α : ℝ) (closure Ω) (u a) (C * ‖a‖) := by
  obtain ⟨_T, _hT, C, hC, hb⟩ := exists_closedDomainJetsCLM_and_bound
    hΩ hUD hα u hadd hsmul hB hvalue hfirst
  exact ⟨C, hC, hb⟩

end RadialPower.SharpSchauder
