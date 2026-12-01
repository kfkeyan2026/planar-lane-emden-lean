import FiniteTailBranchJets
import FiniteExpansionProfileJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def Solution.reciprocalCoordinateU {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (z : ℝ×(ℝ×ℝ)) : ComplexPotentialData.SquaredProfileParameter :=
  (z.1/z.2.1,(sol.reciprocalParameterBranch hs z).1)

def Solution.reciprocalCoordinateV {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (z : ℝ×(ℝ×ℝ)) : ComplexPotentialData.SquaredProfileParameter :=
  (z.1,(sol.reciprocalParameterBranch hs z).2)

theorem Solution.reciprocal_coordinates_contDiffWithinAt {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ContDiffWithinAt ℝ N (sol.reciprocalCoordinateU hs)
      (Ici (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ))) (0,(κ,0)) ∧
    ContDiffWithinAt ℝ N (sol.reciprocalCoordinateV hs)
      (Ici (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ))) (0,(κ,0)) := by
  have hb := sol.reciprocalParameterBranch_contDiffWithinAt hs hκ N
  constructor
  · exact (contDiffWithinAt_fst.div contDiffWithinAt_snd.fst hκ.ne').prodMk hb.fst
  · exact contDiffWithinAt_fst.prodMk hb.snd

theorem Solution.reciprocal_coordinates_uniform_jets {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ z : ℝ×(ℝ×ℝ) in 𝓝 (0,(κ,0)), 0 < z.1 →
      (ContDiffAt ℝ N (sol.reciprocalCoordinateU hs) z ∧
        ∀ n ≤ N, ‖iteratedFDeriv ℝ n (sol.reciprocalCoordinateU hs) z‖ ≤ C) ∧
      (ContDiffAt ℝ N (sol.reciprocalCoordinateV hs) z ∧
        ∀ n ≤ N, ‖iteratedFDeriv ℝ n (sol.reciprocalCoordinateV hs) z‖ ≤ C) := by
  have hreg := sol.reciprocal_coordinates_contDiffWithinAt hs hκ N
  have hS := (uniqueDiffOn_Ici (0:ℝ)).prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ×ℝ))
  obtain ⟨C₁,hC₁,hU⟩ := RadialPower.ContDiffWithinAt.uniform_interior_jets N hreg.1 hS (by simp)
  obtain ⟨C₂,hC₂,hV⟩ := RadialPower.ContDiffWithinAt.uniform_interior_jets N hreg.2 hS (by simp)
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hU,hV] with z hzU hzV hz
  have hzS : z ∈ Ici (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ)) := by simp [hz.le]
  have hSy : Ici (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ)) ∈ 𝓝 z :=
    mem_nhds_iff.mpr ⟨Ioi (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ)),
      prod_mono Ioi_subset_Ici_self Subset.rfl,isOpen_Ioi.prod isOpen_univ,by simp [hz]⟩
  have hu := (hzU hzS).2 hSy
  have hv := (hzV hzS).2 hSy
  exact ⟨⟨hu.1,fun n hn => (hu.2 n hn).trans (le_max_left _ _)⟩,
    ⟨hv.1,fun n hn => (hv.2 n hn).trans (le_max_right _ _)⟩⟩

end RadialShooting

#print axioms RadialShooting.Solution.reciprocal_coordinates_contDiffWithinAt
#print axioms RadialShooting.Solution.reciprocal_coordinates_uniform_jets
