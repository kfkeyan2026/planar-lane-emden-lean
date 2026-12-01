import FiniteExpansionEvenRootSmooth
import FiniteExpansionLocalExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section
universe u

namespace RadialPower
variable {P F : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A local even signed branch gives genuine joint right-parameter regularity.
The parameter space may be any finite-dimensional real normed space; the
codomain may be an arbitrary real Banach space. -/
theorem locally_even_sqrt_contDiffWithinAt (N : ℕ) {f : P × ℝ → F} {p : P}
    (hf : ContDiffAt ℝ (2*N : ℕ) f (p,0))
    (he : (fun z : P × ℝ => f (z.1,-z.2)) =ᶠ[𝓝 (p,0)] f) :
    ContDiffWithinAt ℝ N (fun z : P × ℝ => f (z.1,Real.sqrt z.2))
      (univ ×ˢ Ici 0) (p,0) := by
  obtain ⟨U,hU,hfU⟩ := hf.contDiffOn le_rfl
    (by intro h; exact (ENat.natCast_ne_coe_top (2*N) h).elim)
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨g,hg,hgf⟩ := exists_finite_contDiff_extension
    (2*N : ℕ) f (p,0) ⟨r,hr,by
      convert hfU.mono hrU using 1; simp⟩
  let gEven : P × ℝ → F := fun z => (1/2 : ℝ) • (g z + g (z.1,-z.2))
  have hgEven : ContDiff ℝ (2*N : ℕ) gEven := by
    exact (hg.add (hg.comp (contDiff_fst.prodMk contDiff_snd.neg))).const_smul (1/2 : ℝ)
  have hEven : ∀ q t, gEven (q,-t) = gEven (q,t) := by
    intro q t
    simp only [gEven, neg_neg, add_comm]
  have hflip : Tendsto (fun z : P × ℝ => (z.1,-z.2)) (𝓝 (p,0)) (𝓝 (p,0)) := by
    simpa [ContinuousAt] using (continuous_fst.prodMk continuous_snd.neg :
      Continuous (fun z : P × ℝ => (z.1,-z.2))).continuousAt (x := (p,0))
  have hgEq : gEven =ᶠ[𝓝 (p,0)] f := by
    filter_upwards [hgf,hgf.comp_tendsto hflip,he] with z hz hzn hez
    change g (z.1,-z.2) = f (z.1,-z.2) at hzn
    dsimp only [gEven]
    rw [hz,hzn,hez,← two_smul ℝ (f z),smul_smul]
    norm_num
  have hroot : Tendsto (fun z : P × ℝ => (z.1,Real.sqrt z.2))
      (𝓝 (p,0)) (𝓝 (p,0)) := by
    simpa [ContinuousAt] using (continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd) :
      Continuous (fun z : P × ℝ => (z.1,Real.sqrt z.2))).continuousAt (x := (p,0))
  have hrootEq := hgEq.comp_tendsto hroot
  have hcd := contDiffOn_evenRootCompose N hgEven hEven (p,0)
    (by simp)
  exact hcd.congr_of_eventuallyEq (hrootEq.symm.filter_mono nhdsWithin_le_nhds)
    hrootEq.symm.eq_of_nhds

theorem locally_even_sqrt_fst_contDiffWithinAt (N : ℕ) {f : ℝ × P → F} {p : P}
    (hf : ContDiffAt ℝ (2*N : ℕ) f (0,p))
    (he : (fun z : ℝ × P => f (-z.1,z.2)) =ᶠ[𝓝 (0,p)] f) :
    ContDiffWithinAt ℝ N (fun z : ℝ × P => f (Real.sqrt z.1,z.2))
      (Ici 0 ×ˢ univ) (0,p) := by
  let fSwap : P × ℝ → F := fun z => f (z.2,z.1)
  have hs : ContDiffAt ℝ (2*N : ℕ) fSwap (p,0) :=
    hf.comp (p,0) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hswap : Tendsto (fun z : P × ℝ => (z.2,z.1)) (𝓝 (p,0)) (𝓝 (0,p)) :=
    (continuous_snd.prodMk continuous_fst).continuousAt
  have heSwap : (fun z : P × ℝ => fSwap (z.1,-z.2)) =ᶠ[𝓝 (p,0)] fSwap :=
    he.comp_tendsto hswap
  have hh := locally_even_sqrt_contDiffWithinAt N hs heSwap
  exact hh.comp (f := fun z : ℝ × P => (z.2,z.1)) (0,p)
    (contDiffWithinAt_snd.prodMk contDiffWithinAt_fst)
    (fun z hz => ⟨mem_univ z.2,hz.1⟩)

theorem locally_even_sqrt_fst_contDiffWithinAt_infty {f : ℝ × P → F} {p : P}
    (hf : ∀ N : ℕ, ContDiffAt ℝ N f (0,p))
    (he : (fun z : ℝ × P => f (-z.1,z.2)) =ᶠ[𝓝 (0,p)] f) :
    ContDiffWithinAt ℝ ∞ (fun z : ℝ × P => f (Real.sqrt z.1,z.2))
      (Ici 0 ×ˢ univ) (0,p) := by
  apply contDiffWithinAt_infty.mpr
  intro N
  exact locally_even_sqrt_fst_contDiffWithinAt N (hf (2*N)) he

end RadialPower

#print axioms RadialPower.locally_even_sqrt_contDiffWithinAt
#print axioms RadialPower.locally_even_sqrt_fst_contDiffWithinAt
#print axioms RadialPower.locally_even_sqrt_fst_contDiffWithinAt_infty
