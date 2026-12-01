import FiniteExpansionRightParameterBranch
import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- Finite-order continuity of the true within jets gives one common local
bound. At every interior point these are the ordinary Frechet derivatives. -/
theorem ContDiffWithinAt.uniform_interior_jets
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S : Set E} {x : E} (N : ℕ)
    (hf : ContDiffWithinAt ℝ N f S x) (hS : UniqueDiffOn ℝ S) (hx : x ∈ S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ∈ S →
      (∀ n ≤ N, ‖iteratedFDerivWithin ℝ n f S y‖ ≤ C) ∧
      (S ∈ 𝓝 y → ContDiffAt ℝ N f y ∧
        ∀ n ≤ N, ‖iteratedFDeriv ℝ n f y‖ ≤ C) := by
  have hj : ∀ n : Fin (N+1), ∀ᶠ y in 𝓝[S] x,
      ‖iteratedFDerivWithin ℝ (n:ℕ) f S y‖ <
        ‖iteratedFDerivWithin ℝ (n:ℕ) f S x‖+1 := by
    intro n
    have hn : (n:ℕ) ≤ N := by omega
    exact (hf.continuousWithinAt_iteratedFDerivWithin hS
      (by exact_mod_cast hn) hx).norm (Iio_mem_nhds (by linarith))
  have hjall := (Filter.eventually_all.mpr hj)
  have hreg : ∀ᶠ y in 𝓝[S] x, ContDiffWithinAt ℝ N f S y := by
    simpa only [insert_eq_of_mem hx] using hf.eventually (by simp)
  let C := 1+∑ n : Fin (N+1), ‖iteratedFDerivWithin ℝ (n:ℕ) f S x‖
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  refine ⟨C,hC,?_⟩
  rw [eventually_nhdsWithin_iff] at hjall hreg
  filter_upwards [hjall,hreg] with y hyj hyr hy
  have hb : ∀ n ≤ N, ‖iteratedFDerivWithin ℝ n f S y‖ ≤ C := by
    intro n hn
    have hh := hyj hy ⟨n,by omega⟩
    have hsum := Finset.single_le_sum
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin (N+1)))) =>
        norm_nonneg (iteratedFDerivWithin ℝ (i:ℕ) f S x))
      (Finset.mem_univ (⟨n,by omega⟩ : Fin (N+1)))
    dsimp [C]
    dsimp only at hh hsum
    linarith
  refine ⟨hb,fun hSy => ?_⟩
  have hd := (hyr hy).contDiffAt hSy
  refine ⟨hd,fun n hn => ?_⟩
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv hS
    (hd.of_le (by exact_mod_cast hn)) hy]
  exact hb n hn

end RadialPower

namespace RadialShooting

/-- Actual mixed reciprocal/exponent-ratio/central jets of the IFT branch
are uniformly bounded on a one-sided neighborhood, including its boundary. -/
theorem Solution.reciprocalParameterBranch_uniform_jets {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ z : ℝ×(ℝ×ℝ) in 𝓝 (0,(κ,0)), 0 ≤ z.1 →
      (∀ n ≤ N, ‖iteratedFDerivWithin ℝ n (sol.reciprocalParameterBranch hs)
        (Ici (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ))) z‖ ≤ C) ∧
      (0 < z.1 → ContDiffAt ℝ N (sol.reciprocalParameterBranch hs) z ∧
        ∀ n ≤ N, ‖iteratedFDeriv ℝ n (sol.reciprocalParameterBranch hs) z‖ ≤ C) := by
  obtain ⟨C,hC,hj⟩ := RadialPower.ContDiffWithinAt.uniform_interior_jets N
    (sol.reciprocalParameterBranch_contDiffWithinAt hs hκ N)
    ((uniqueDiffOn_Ici (0:ℝ)).prod uniqueDiffOn_univ) (by simp)
  refine ⟨C,hC,?_⟩
  filter_upwards [hj] with z hz hz0
  have hh := hz (by simpa only [mem_prod,mem_Ici,mem_univ,and_true] using hz0)
  refine ⟨hh.1,fun hzpos => hh.2 ?_⟩
  exact mem_nhds_iff.mpr ⟨Ioi (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ)),
    prod_mono Ioi_subset_Ici_self Subset.rfl,isOpen_Ioi.prod isOpen_univ,by simp [hzpos]⟩

end RadialShooting

#print axioms RadialPower.ContDiffWithinAt.uniform_interior_jets
#print axioms RadialShooting.Solution.reciprocalParameterBranch_uniform_jets
