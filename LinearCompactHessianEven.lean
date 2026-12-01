import LinearCompactH2RieszL2
import LinearDoubleRieszLpCompatibility

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

/-- Genuine whole-plane Hessian gain for a compact H2 function: only
the negative Laplacian is required in the higher exponent. The constant
is uniform in the function, support, and choice of Sobolev representatives. -/
theorem compactH2_hessian_even_bound (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ} (K : Set E)
      (w : DeGiorgi.MemW1pWitness 2 u univ)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ),
      IsCompact K → (∀ x, x ∉ K → u x = 0) →
      MemLp (compactH2NegativeLaplacian K w wd) (2*n : ℕ) volume →
      ∀ i j : Fin 2,
        MemLp (fun x => (wd i).weakGrad x j) (2*n : ℕ) volume ∧
        (eLpNorm (fun x => (wd i).weakGrad x j) (2*n : ℕ) volume).toReal ≤
          C * (eLpNorm (compactH2NegativeLaplacian K w wd) (2*n : ℕ) volume).toReal := by
  obtain ⟨C,hC,hb⟩ := directionalHilbertAverageLp_double_uniform_bound n hn
  refine ⟨C,hC,?_⟩
  intro u K w wd hK hu hFp i j
  let F := compactH2NegativeLaplacian K w wd
  let H := compactH2Second K w wd i j
  let f : P → ℝ := F ∘ euclideanPlaneEquiv.symm
  let h : P → ℝ := H ∘ euclideanPlaneEquiv.symm
  have hF2 : MemLp F 2 volume := compactH2NegativeLaplacian_memLp K w wd hK
  have hH2 : MemLp H 2 volume := compactH2Second_memLp K w wd hK i j
  have hf2 : MemLp f 2 μ := hF2.comp_measurePreserving planeEuclidean_measurePreserving
  have hfp : MemLp f (2*n : ℕ) μ := hFp.comp_measurePreserving planeEuclidean_measurePreserving
  have hh2 : MemLp h 2 μ := hH2.comp_measurePreserving planeEuclidean_measurePreserving
  let T := directionalHilbertAverageLp n hn j (directionalHilbertAverageLp n hn i (hfp.toLp f))
  have he : h =ᵐ[μ] (T : P → ℝ) := by
    apply hh2.coeFn_toLp.symm.trans
    have hid := compactH2Second_eq_directionalRiesz K w wd hK hu i j
    change hh2.toLp h = directionalHilbertAverageLp 1 (by omega) j
      (directionalHilbertAverageLp 1 (by omega) i (hf2.toLp f)) at hid
    rw [hid]
    exact directionalHilbertAverageLp_double_compatible_two n hn i j hf2 hfp
  have hhp : MemLp h (2*n : ℕ) μ := (memLp_congr_ae he).mpr (Lp.memLp T)
  have hHp : MemLp H (2*n : ℕ) volume := by
    have hp := hhp.comp_measurePreserving euclideanPlane_measurePreserving
    simpa only [h,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using hp
  have hAE := compactH2Second_ae K w wd hK hu i j
  refine ⟨(memLp_congr_ae hAE).mpr hHp,?_⟩
  rw [eLpNorm_congr_ae hAE]
  change (eLpNorm H (2*n : ℕ) volume).toReal ≤ C * (eLpNorm F (2*n : ℕ) volume).toReal
  have hhNorm : eLpNorm h (2*n : ℕ) μ = eLpNorm H (2*n : ℕ) volume :=
    eLpNorm_comp_measurePreserving hH2.aestronglyMeasurable planeEuclidean_measurePreserving
  have hfNorm : eLpNorm f (2*n : ℕ) μ = eLpNorm F (2*n : ℕ) volume :=
    eLpNorm_comp_measurePreserving hF2.aestronglyMeasurable planeEuclidean_measurePreserving
  rw [← hhNorm,← hfNorm,eLpNorm_congr_ae he,← Lp.norm_def,← Lp.norm_toLp f hfp]
  exact hb i j (hfp.toLp f)

/-- The whole-plane estimate applies to the original distributional
Poisson source, identified internally from its genuine weak equation. -/
theorem compact_poisson_hessian_even_bound (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] :
    ∃ C : ℝ, 0 < C ∧ ∀ {u f : E → ℝ} (K : Set E)
      (w : DeGiorgi.MemW1pWitness 2 u univ)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ),
      IsCompact K → (∀ x, x ∉ K → u x = 0) →
      MemLp f (2*n : ℕ) volume →
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, u x * Laplacian.laplacian φ x) = -(∫ x, f x * φ x)) →
      ∀ i j : Fin 2,
        MemLp (fun x => (wd i).weakGrad x j) (2*n : ℕ) volume ∧
        (eLpNorm (fun x => (wd i).weakGrad x j) (2*n : ℕ) volume).toReal ≤
          C * (eLpNorm f (2*n : ℕ) volume).toReal := by
  obtain ⟨C,hC,hb⟩ := compactH2_hessian_even_bound n hn
  refine ⟨C,hC,?_⟩
  intro u f K w wd hK hu hf hp i j
  have he := compactH2_poisson_source_ae K w wd hK hu
    (hf.locallyIntegrable (Fact.out : (1:ℝ≥0∞) ≤ (2*n : ℕ))) hp
  have hF : MemLp (compactH2NegativeLaplacian K w wd) (2*n : ℕ) volume :=
    (memLp_congr_ae he).mp hf
  obtain ⟨hm,hbnd⟩ := hb K w wd hK hu hF i j
  exact ⟨hm,by simpa only [eLpNorm_congr_ae he] using hbnd⟩

end RadialPower.ProjectedLinear
