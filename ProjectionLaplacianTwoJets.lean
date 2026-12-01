import ProjectionWeakPoisson
import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff BigOperators

namespace RadialPower.ProjectionWeak

private def firstPartial (f : Plane → ℝ) (i : Fin 2) : Plane → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i 1)

private def secondPartial (f : Plane → ℝ) (i : Fin 2) : Plane → ℝ :=
  fun x => fderiv ℝ (firstPartial f i) x (EuclideanSpace.single i 1)

private theorem contDiff_firstPartial
    {f : Plane → ℝ} (hf : ContDiff ℝ 4 f) (i : Fin 2) :
    ContDiff ℝ 3 (firstPartial f i) := by
  exact (hf.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const

private theorem contDiff_secondPartial
    {f : Plane → ℝ} (hf : ContDiff ℝ 4 f) (i : Fin 2) :
    ContDiff ℝ 2 (secondPartial f i) := by
  exact ((contDiff_firstPartial hf i).fderiv_right
    (m := 2) (by norm_num)).clm_apply contDiff_const

private theorem negative_laplacian_eq_coordinate_partials
    {f : Plane → ℝ} (hf : ContDiff ℝ 4 f) :
    (fun x => -Laplacian.laplacian f x) =
      fun x => -(∑ i : Fin 2, secondPartial f i x) := by
  funext x
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  rw [laplacian_eq_coordinate_sum hf2.contDiffAt]
  rfl

/-- A globally C4 lifting produces a globally C2 negative Laplacian. -/
theorem contDiff_negative_laplacian_of_four
    {f : Plane → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 2 (fun x => -Laplacian.laplacian f x) := by
  rw [negative_laplacian_eq_coordinate_partials hf]
  exact (ContDiff.sum fun i _ => contDiff_secondPartial hf i).neg

private theorem norm_iteratedFDeriv_firstPartial_le
    {f : Plane → ℝ} (hf : ContDiff ℝ 4 f)
    (i : Fin 2) (x : Plane) (n : ℕ) (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (firstPartial f i) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  have hfd : ContDiff ℝ 3 (fderiv ℝ f) :=
    hf.fderiv_right (m := 3) (by norm_num)
  have hn' : (n : ℕ∞ω) ≤ 3 := by exact_mod_cast hn
  have he : ‖(EuclideanSpace.single i 1 : Plane)‖ = 1 := by
    simp
  have hb := norm_iteratedFDeriv_clm_apply_const
    (c := (EuclideanSpace.single i 1 : Plane))
    (x := x) hfd.contDiffAt hn'
  change
    ‖iteratedFDeriv ℝ n
      (fun y => (fderiv ℝ f y) (EuclideanSpace.single i 1)) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f x‖
  simpa only [he, one_mul, norm_iteratedFDeriv_fderiv] using hb

private theorem norm_iteratedFDeriv_secondPartial_le
    {f : Plane → ℝ} (hf : ContDiff ℝ 4 f)
    (i : Fin 2) (x : Plane) (n : ℕ) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (secondPartial f i) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 2) f x‖ := by
  have hfd : ContDiff ℝ 2 (fderiv ℝ (firstPartial f i)) :=
    (contDiff_firstPartial hf i).fderiv_right (m := 2) (by norm_num)
  have hn' : (n : ℕ∞ω) ≤ 2 := by exact_mod_cast hn
  have he : ‖(EuclideanSpace.single i 1 : Plane)‖ = 1 := by
    simp
  have hb := norm_iteratedFDeriv_clm_apply_const
    (c := (EuclideanSpace.single i 1 : Plane))
    (x := x) hfd.contDiffAt hn'
  have hfirst :
      ‖iteratedFDeriv ℝ n (secondPartial f i) x‖ ≤
        ‖iteratedFDeriv ℝ (n + 1) (firstPartial f i) x‖ := by
    change
      ‖iteratedFDeriv ℝ n
        (fun y => (fderiv ℝ (firstPartial f i) y)
          (EuclideanSpace.single i 1)) x‖ ≤
        ‖iteratedFDeriv ℝ (n + 1) (firstPartial f i) x‖
    simpa only [he, one_mul, norm_iteratedFDeriv_fderiv] using hb
  have hnext := norm_iteratedFDeriv_firstPartial_le hf i x (n + 1) (by omega)
  have hnext' :
      ‖iteratedFDeriv ℝ (n + 1) (firstPartial f i) x‖ ≤
        ‖iteratedFDeriv ℝ (n + 2) f x‖ := by
    simpa only [Nat.add_assoc] using hnext
  exact hfirst.trans hnext'

/-- Every genuine source jet through order two is bounded by twice the
corresponding lifting jet two orders higher, including order zero. -/
theorem norm_iteratedFDeriv_negative_laplacian_le
    {f : Plane → ℝ} (hf : ContDiff ℝ 4 f)
    (x : Plane) (n : ℕ) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (fun z => -Laplacian.laplacian f z) x‖ ≤
      2 * ‖iteratedFDeriv ℝ (n + 2) f x‖ := by
  have hn' : (n : ℕ∞ω) ≤ 2 := by exact_mod_cast hn
  have hpartials (i : Fin 2) : ContDiff ℝ n (secondPartial f i) :=
    (contDiff_secondPartial hf i).of_le hn'
  have hneg :
      iteratedFDeriv ℝ n (fun z => -(∑ i : Fin 2, secondPartial f i z)) x =
        -iteratedFDeriv ℝ n (fun z => ∑ i : Fin 2, secondPartial f i z) x := by
    exact congrFun
      (iteratedFDeriv_neg (𝕜 := ℝ) (i := n)
        (f := fun z => ∑ i : Fin 2, secondPartial f i z)) x
  have hderiv_sum :
      iteratedFDeriv ℝ n (fun z => ∑ i : Fin 2, secondPartial f i z) x =
        ∑ i : Fin 2, iteratedFDeriv ℝ n (secondPartial f i) x := by
    have h := iteratedFDeriv_sum
      (𝕜 := ℝ) (i := n) (u := Finset.univ) (f := secondPartial f)
      (fun i _ => hpartials i)
    simpa only [Finset.sum_apply] using congrFun h x
  rw [negative_laplacian_eq_coordinate_partials hf, hneg, norm_neg, hderiv_sum]
  calc
    ‖∑ i : Fin 2, iteratedFDeriv ℝ n (secondPartial f i) x‖
        ≤ ∑ i : Fin 2, ‖iteratedFDeriv ℝ n (secondPartial f i) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 2, ‖iteratedFDeriv ℝ (n + 2) f x‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact norm_iteratedFDeriv_secondPartial_le hf i x n hn
    _ = 2 * ‖iteratedFDeriv ℝ (n + 2) f x‖ := by
      rw [Fin.sum_univ_two]
      ring

/-- Original lifting jets through order four control all source jets
through order two on an arbitrary set. -/
theorem negative_laplacian_two_jet_bound
    {f : Plane → ℝ} (hf : ContDiff ℝ 4 f)
    {K : Set Plane} {M : ℝ} (_hM : 0 ≤ M)
    (hjets : ∀ x ∈ K, ∀ n : ℕ, n ≤ 4 →
      ‖iteratedFDeriv ℝ n f x‖ ≤ M) :
    ContDiff ℝ 2 (fun x => -Laplacian.laplacian f x) ∧
      ∀ x ∈ K, ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDeriv ℝ n (fun z => -Laplacian.laplacian f z) x‖
          ≤ 2 * M := by
  refine ⟨contDiff_negative_laplacian_of_four hf, ?_⟩
  intro x hx n hn
  exact (norm_iteratedFDeriv_negative_laplacian_le hf x n hn).trans
    (mul_le_mul_of_nonneg_left
      (hjets x hx (n + 2) (by omega)) (by norm_num))

/-- The source estimate has a concrete universal constant chosen before
the lifting, bound, and set. -/
theorem uniform_negative_laplacian_two_jet_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Plane → ℝ), ContDiff ℝ 4 f →
        ∀ (M : ℝ), 0 ≤ M →
          ∀ (K : Set Plane),
            (∀ x ∈ K, ∀ n : ℕ, n ≤ 4 →
              ‖iteratedFDeriv ℝ n f x‖ ≤ M) →
            ContDiff ℝ 2 (fun x => -Laplacian.laplacian f x) ∧
              ∀ x ∈ K, ∀ n : ℕ, n ≤ 2 →
                ‖iteratedFDeriv ℝ n
                  (fun z => -Laplacian.laplacian f z) x‖ ≤ C * M := by
  refine ⟨2, by norm_num, ?_⟩
  intro f hf M hM K hjets
  exact negative_laplacian_two_jet_bound hf hM hjets

end RadialPower.ProjectionWeak
