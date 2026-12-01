import Mathlib
import FiniteExpansionProfileJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.MatchingGreen

theorem spatial_iteratedFDeriv_eq
    {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : P × E → G} (n : ℕ) {p : P} {x : E}
    (hF : ContDiffAt ℝ n F (p, x)) :
    iteratedFDeriv ℝ n (fun y => F (p, y)) x =
      (iteratedFDeriv ℝ n F (p, x)).compContinuousLinearMap
        (fun _ : Fin n => ContinuousLinearMap.inr ℝ P E) := by
  let L : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  have hbase : ContDiffAt ℝ n F (L x + (p, 0)) := by
    simpa [L] using hF
  have ht : ContDiffAt ℝ n (fun z : P × E => F (z + (p, 0))) (L x) :=
    hbase.comp (L x) (contDiffAt_id.add contDiffAt_const)
  have hh := RadialPower.iteratedFDeriv_comp_linear_local n L ht
  simpa [L, Function.comp_def, iteratedFDeriv_comp_add_right] using hh

theorem spatial_iteratedFDeriv_contDiffOn
    {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : P × E → G} {U : Set P} (hU : IsOpen U) (m n : ℕ)
    (hF : ContDiffOn ℝ (m + n : ℕ) F (U ×ˢ Set.univ)) :
    ContDiffOn ℝ m
      (fun z : P × E => iteratedFDeriv ℝ n (fun y => F (z.1, y)) z.2)
      (U ×ˢ Set.univ) := by
  have hopen : IsOpen (U ×ˢ (Set.univ : Set E)) := hU.prod isOpen_univ
  let A :
      ContinuousMultilinearMap ℝ (fun _ : Fin n => P × E) G →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inr ℝ P E)
  have hJ : ContDiffOn ℝ m
      (fun z : P × E => A (iteratedFDeriv ℝ n F z))
      (U ×ˢ Set.univ) := by
    intro z hz
    have hzF : ContDiffAt ℝ (m + n : ℕ) F z :=
      (hF z hz).contDiffAt (hopen.mem_nhds hz)
    exact ((hzF.iteratedFDeriv_right (by simp)).continuousLinearMap_comp A).contDiffWithinAt
  apply hJ.congr
  intro z hz
  have hzF : ContDiffAt ℝ n F z :=
    ((hF z hz).contDiffAt (hopen.mem_nhds hz)).of_le (by
      norm_cast
      omega)
  have heq := spatial_iteratedFDeriv_eq n (p := z.1) (x := z.2) hzF
  simpa [A] using heq

theorem spatial_iteratedFDeriv_uniform_two_jets
    {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : P × E → G} {U Kp : Set P} {Kx : Set E}
    (hU : IsOpen U) (hKp : IsCompact Kp) (hKx : IsCompact Kx)
    (hsub : Kp ⊆ U) (n : ℕ)
    (hF : ContDiffOn ℝ (n + 2 : ℕ) F (U ×ˢ Set.univ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Kp ×ˢ Kx, ∀ j : ℕ, j ≤ 2 →
      ‖iteratedFDeriv ℝ j
        (fun w : P × E => iteratedFDeriv ℝ n (fun y => F (w.1, y)) w.2) z‖ ≤ C := by
  let S : P × E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G :=
    fun w => iteratedFDeriv ℝ n (fun y => F (w.1, y)) w.2
  have hS : ContDiffOn ℝ (2 : ℕ) S (U ×ˢ Set.univ) := by
    apply spatial_iteratedFDeriv_contDiffOn hU 2 n
    simpa [Nat.add_comm] using hF
  have hopen : IsOpen (U ×ˢ (Set.univ : Set E)) := hU.prod isOpen_univ
  have hKsub : Kp ×ˢ Kx ⊆ U ×ˢ (Set.univ : Set E) := by
    intro z hz
    exact ⟨hsub hz.1, Set.mem_univ z.2⟩
  have hbounds : ∀ j : Fin 3, ∃ B : ℝ,
      ∀ z ∈ Kp ×ˢ Kx, ‖iteratedFDeriv ℝ (j : ℕ) S z‖ ≤ B := by
    intro j
    apply (hKp.prod hKx).exists_bound_of_continuousOn
    intro z hz
    have hzS : ContDiffAt ℝ (2 : ℕ) S z :=
      (hS z (hKsub hz)).contDiffAt (hopen.mem_nhds (hKsub hz))
    have hj : (j : ℕ) ≤ 2 := by omega
    have hjet : ContDiffAt ℝ (0 : ℕ)
        (iteratedFDeriv ℝ (j : ℕ) S) z :=
      hzS.iteratedFDeriv_right (by
        norm_cast
        omega)
    exact hjet.continuousAt.continuousWithinAt
  choose B hB using hbounds
  refine ⟨1 + ∑ j : Fin 3, |B j|, ?_, ?_⟩
  · have hnonneg : 0 ≤ ∑ j : Fin 3, |B j| :=
      Finset.sum_nonneg (fun j _ => abs_nonneg (B j))
    linarith
  · intro z hz j hj
    let i : Fin 3 := ⟨j, by omega⟩
    have hb : ‖iteratedFDeriv ℝ j S z‖ ≤ B i := hB i z hz
    have hi : |B i| ≤ ∑ k : Fin 3, |B k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (B k)) (Finset.mem_univ i)
    have habs : B i ≤ |B i| := le_abs_self (B i)
    change ‖iteratedFDeriv ℝ j S z‖ ≤ 1 + ∑ k : Fin 3, |B k|
    linarith

end RadialPower.MatchingGreen
