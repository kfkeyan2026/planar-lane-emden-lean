import NonlinearNormalizedSpatialSobolev
import NonlinearSpatialClassicalSobolev
import ProjectionCompactHigherNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace RadialPower.Residual.Spatial

open ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem classicalPartial_tsupport_subset
    (f : E → ℝ) (i : Fin 2) :
    tsupport (classicalPartial f i) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  have hd : x ∈ Function.support (fderiv ℝ f) := by
    intro hz
    apply hx
    change fderiv ℝ f x (EuclideanSpace.single i 1) = 0
    rw [hz]
    rfl
  exact tsupport_fderiv_subset ℝ (f := f)
    (subset_closure hd)

private theorem actual_w12_size_restrict_eq
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Set.univ)
    (hu : Function.support u ⊆ Ω)
    (hw : ∀ i : Fin 2,
      Function.support (fun x => w.weakGrad x i) ⊆ Ω) :
    w12Size (w.restrict hΩ (subset_univ Ω)) = w12Size w := by
  have h0norm (p : ℝ≥0∞) :
      eLpNorm u p (volume.restrict Ω) = eLpNorm u p volume :=
    eLpNorm_restrict_eq_of_support_subset hu
  have hcnorm (i : Fin 2) (p : ℝ≥0∞) :
      eLpNorm (fun x => w.weakGrad x i) p (volume.restrict Ω) =
        eLpNorm (fun x => w.weakGrad x i) p volume :=
    eLpNorm_restrict_eq_of_support_subset (hw i)
  change l2Size Ω u + ∑ i : Fin 2, l2Size Ω (fun x => w.weakGrad x i) =
    l2Size Set.univ u +
      ∑ i : Fin 2, l2Size Set.univ (fun x => w.weakGrad x i)
  simp only [l2Size, Measure.restrict_univ]
  rw [h0norm 2]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hcnorm i 2]

theorem actual_w22_size_restrict_eq_of_support_subset
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Set.univ)
    (wd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Set.univ)
    (hu : Function.support u ⊆ Ω)
    (hw : ∀ i : Fin 2,
      Function.support (fun x => w.weakGrad x i) ⊆ Ω)
    (hwd : ∀ i j : Fin 2,
      Function.support (fun x => (wd i).weakGrad x j) ⊆ Ω) :
    w22Size (w.restrict hΩ (subset_univ Ω))
        (fun i => (wd i).restrict hΩ (subset_univ Ω)) =
      w22Size w wd := by
  unfold w22Size
  rw [actual_w12_size_restrict_eq hΩ w hu hw]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact actual_w12_size_restrict_eq hΩ (wd i) (hw i) (hwd i)

/-- A fixed compact C² cutoff gives a genuine global W²,² extension,
with its norm constant independent of the open set and the input. -/
theorem compact_cutoff_w22_extension_uniform
    {η : E → ℝ} (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set E) (f : E → ℝ) (D : ℝ),
        IsOpen Ω →
        tsupport η ⊆ Ω →
        ContDiffOn ℝ 2 f Ω →
        HasActualW22Bound f Ω D →
        ContDiff ℝ 2 (fun x => η x * f x) ∧
        HasCompactSupport (fun x => η x * f x) ∧
        HasActualW22Bound (fun x => η x * f x) Set.univ (C * D) := by
  obtain ⟨C, hC, hmul⟩ := compactC2_mul_uniform_w22Size_le hη hc
  refine ⟨C, hC, ?_⟩
  intro Ω f D hΩ hs hf hbound
  obtain ⟨v, vd, hv⟩ := hbound
  let g : E → ℝ := fun x => η x * f x
  have hzero (x : E) (hx : x ∉ tsupport η) :
      g =ᶠ[𝓝 x] (fun _ : E => (0 : ℝ)) := by
    have hn : ∀ᶠ y in 𝓝 x, y ∉ tsupport η :=
      (isClosed_tsupport η).isOpen_compl.mem_nhds hx
    filter_upwards [hn] with y hy
    dsimp [g]
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hg : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport η
    · exact hη.contDiffAt.mul
        (hf.contDiffAt (hΩ.mem_nhds (hs hx)))
    · apply (contDiffAt_const :
        ContDiffAt ℝ 2 (fun _ : E => (0 : ℝ)) x).congr_of_eventuallyEq
      exact hzero x hx
  have hgs : tsupport g ⊆ tsupport η := tsupport_mul_subset_left
  have hgc : HasCompactSupport g :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport g) hgs
  have hgΩ : tsupport g ⊆ Ω := hgs.trans hs
  have hp (i : Fin 2) :
      ContDiff ℝ 1 (classicalPartial g i) :=
    (hg.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hpc (i : Fin 2) :
      HasCompactSupport (classicalPartial g i) := by
    exact hgc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  let w : DeGiorgi.MemW1pWitness 2 g Set.univ :=
    compactC1SobolevWitness isOpen_univ
      (hg.of_le (by norm_num)) hgc
  let wd (i : Fin 2) :
      DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Set.univ :=
    compactC1SobolevWitness isOpen_univ (hp i) (hpc i)
  have h0 : Function.support g ⊆ Ω :=
    (subset_closure : Function.support g ⊆ tsupport g).trans hgΩ
  have h1 (i : Fin 2) :
      Function.support (fun x => w.weakGrad x i) ⊆ Ω := by
    change Function.support (classicalPartial g i) ⊆ Ω
    exact
      (subset_closure :
        Function.support (classicalPartial g i) ⊆
          tsupport (classicalPartial g i)).trans
        ((classicalPartial_tsupport_subset g i).trans hgΩ)
  have h2 (i j : Fin 2) :
      Function.support (fun x => (wd i).weakGrad x j) ⊆ Ω := by
    change Function.support (classicalPartial (classicalPartial g i) j) ⊆ Ω
    exact
      (subset_closure :
        Function.support (classicalPartial (classicalPartial g i) j) ⊆
          tsupport (classicalPartial (classicalPartial g i) j)).trans
        ((classicalPartial_tsupport_subset (classicalPartial g i) j).trans
          ((classicalPartial_tsupport_subset g i).trans hgΩ))
  have heq :
      w22Size (w.restrict hΩ (subset_univ Ω))
          (fun i => (wd i).restrict hΩ (subset_univ Ω)) =
        w22Size w wd :=
    actual_w22_size_restrict_eq_of_support_subset hΩ w wd h0 h1 h2
  have hrestricted :
      w22Size (w.restrict hΩ (subset_univ Ω))
          (fun i => (wd i).restrict hΩ (subset_univ Ω)) ≤
        C * w22Size v vd :=
    hmul Ω hΩ f v vd
      (w.restrict hΩ (subset_univ Ω))
      (fun i => (wd i).restrict hΩ (subset_univ Ω))
  refine ⟨hg, hgc, w, wd, ?_⟩
  calc
    w22Size w wd =
        w22Size (w.restrict hΩ (subset_univ Ω))
          (fun i => (wd i).restrict hΩ (subset_univ Ω)) := heq.symm
    _ ≤ C * w22Size v vd := hrestricted
    _ ≤ C * D := mul_le_mul_of_nonneg_left hv hC.le

end RadialPower.Residual.Spatial
