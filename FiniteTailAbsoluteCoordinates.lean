import FiniteTailReciprocalCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def Solution.absoluteReciprocalCoordinateU {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (z : ℝ×(ℝ×ℝ)) : ComplexPotentialData.SquaredProfileParameter :=
  sol.reciprocalCoordinateU hs (z.1,(z.2.1,z.2.2-s))

def Solution.absoluteReciprocalCoordinateV {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (z : ℝ×(ℝ×ℝ)) : ComplexPotentialData.SquaredProfileParameter :=
  sol.reciprocalCoordinateV hs (z.1,(z.2.1,z.2.2-s))

theorem Solution.absolute_reciprocal_coordinates_uniform_jets {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ z : ℝ×(ℝ×ℝ) in 𝓝 (0,(κ,s)), 0 < z.1 →
      (ContDiffAt ℝ N (sol.absoluteReciprocalCoordinateU hs) z ∧
        ∀ n ≤ N, ‖iteratedFDeriv ℝ n (sol.absoluteReciprocalCoordinateU hs) z‖ ≤ C) ∧
      (ContDiffAt ℝ N (sol.absoluteReciprocalCoordinateV hs) z ∧
        ∀ n ≤ N, ‖iteratedFDeriv ℝ n (sol.absoluteReciprocalCoordinateV hs) z‖ ≤ C) := by
  let S := Ici (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ))
  let γ : ℝ×(ℝ×ℝ) → ℝ×(ℝ×ℝ) := fun z => (z.1,(z.2.1,z.2.2-s))
  have hγ : ContDiffWithinAt ℝ N γ S (0,(κ,s)) :=
    contDiffWithinAt_fst.prodMk
      (contDiffWithinAt_snd.fst.prodMk (contDiffWithinAt_snd.snd.sub contDiffWithinAt_const))
  have hγS : MapsTo γ S S := by intro z hz; exact ⟨hz.1,mem_univ _⟩
  have hreg := sol.reciprocal_coordinates_contDiffWithinAt hs hκ N
  have hu : ContDiffWithinAt ℝ N (sol.reciprocalCoordinateU hs) S (γ (0,(κ,s))) := by
    simpa [γ,S] using hreg.1
  have hv : ContDiffWithinAt ℝ N (sol.reciprocalCoordinateV hs) S (γ (0,(κ,s))) := by
    simpa [γ,S] using hreg.2
  have hu' : ContDiffWithinAt ℝ N (sol.absoluteReciprocalCoordinateU hs) S (0,(κ,s)) :=
    hu.comp _ hγ hγS
  have hv' : ContDiffWithinAt ℝ N (sol.absoluteReciprocalCoordinateV hs) S (0,(κ,s)) :=
    hv.comp _ hγ hγS
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici (0:ℝ)).prod uniqueDiffOn_univ
  obtain ⟨C₁,hC₁,hU⟩ := RadialPower.ContDiffWithinAt.uniform_interior_jets N hu' hS (by simp [S])
  obtain ⟨C₂,hC₂,hV⟩ := RadialPower.ContDiffWithinAt.uniform_interior_jets N hv' hS (by simp [S])
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hU,hV] with z hzU hzV hz
  have hzS : z ∈ S := by simp [S,hz.le]
  have hSy : S ∈ 𝓝 z :=
    mem_nhds_iff.mpr ⟨Ioi (0:ℝ) ×ˢ (univ:Set (ℝ×ℝ)),
      prod_mono Ioi_subset_Ici_self Subset.rfl,isOpen_Ioi.prod isOpen_univ,by simp [hz]⟩
  have huj := (hzU hzS).2 hSy
  have hvj := (hzV hzS).2 hSy
  exact ⟨⟨huj.1,fun n hn => (huj.2 n hn).trans (le_max_left _ _)⟩,
    ⟨hvj.1,fun n hn => (hvj.2 n hn).trans (le_max_right _ _)⟩⟩

theorem Solution.global_weight_log_constant {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ r ≥ 0,
      globalLogWeight sol.sourceMajorant r ≤ M*radialLogWeight r := by
  let M := Real.exp (2*(∫ r in Ioi 0,radialSourceWeight r*radialLogWeight r*sol.sourceMajorant r))
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro r hr
  exact ((globalLogWeight_comparable (fun t _ => sol.sourceMajorant_nonneg t)
    (sol.sourceMajorant_integrable hs) hr).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 M) (radialLogWeight_pos hr).le)

end RadialShooting

#print axioms RadialShooting.Solution.absolute_reciprocal_coordinates_uniform_jets
#print axioms RadialShooting.Solution.global_weight_log_constant
