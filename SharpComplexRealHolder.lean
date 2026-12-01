import SharpFlatNewtonWithin
import SharpOddDiskSchauder
import SharpPlaneHessianTransport
import ProjectionActualHolderJets

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

namespace RadialPower.SharpSchauder

open ProjectionBoundaryRegularity SignedGreen DifferentialGeometry.Analysis
open Set Metric Filter

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem holder_planeComplex_im (x : E) :
    (planeComplex x).im = x 1 := by
  change (Complex.orthonormalBasisOneI.repr.symm x).im = x 1
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

private theorem holder_planeComplex_preimage (r : ℝ) :
    planeComplex ⁻¹' flatHalfDisk r =
      Metric.closedBall (0 : E) r ∩ {x : E | 0 ≤ x 1} := by
  ext x
  simp only [Set.mem_preimage, flatHalfDisk, Set.mem_ofPred_eq,
    Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
    planeComplex.norm_map, holder_planeComplex_im]

private theorem holder_uniqueDiffOn_complex_closedHalfDisk
    {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (flatHalfDisk R) := by
  have hc : Convex ℝ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} := by
    convert! (convex_closedBall (0 : ℂ) R).inter
      (convex_halfSpace_im_ge 0) using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall,
      dist_zero_right]
  change UniqueDiffOn ℝ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  apply uniqueDiffOn_convex hc
  let z : ℂ := ((R / 2 : ℝ) : ℂ) * Complex.I
  have hn : ‖z‖ = R / 2 := by
    simp [z, hR.le]
  have hi : z.im = R / 2 := by
    simp [z]
  have ho : IsOpen {w : ℂ | ‖w‖ < R ∧ 0 < w.im} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  refine ⟨z, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset
    (ho.mem_nhds (show ‖z‖ < R ∧ 0 < z.im by
      rw [hn, hi]
      constructor <;> linarith))
    (fun w hw => ⟨hw.1.le, hw.2.le⟩)

theorem plane_closedHalfBall_uniqueDiff {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ
      (Metric.closedBall (0 : E) r ∩ {x : E | 0 ≤ x 1}) := by
  rw [← holder_planeComplex_preimage r]
  exact planeComplex.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mpr
    (holder_uniqueDiffOn_complex_closedHalfDisk hr)

theorem complex_halfDisk_real_jets
    {α N s : ℝ} (hs : 0 < s) {u : ℂ → ℝ}
    (hC : ∀ z ∈ flatHalfDisk s,
      ContDiffWithinAt ℝ 2 u {w : ℂ | 0 ≤ w.im} z)
    (hB : ∀ z ∈ flatHalfDisk s,
      |u z| +
          ‖fderivWithin ℝ u {w : ℂ | 0 ≤ w.im} z‖ +
          ‖iteratedFDerivWithin ℝ 2 u {w : ℂ | 0 ≤ w.im} z‖ ≤ N)
    (hH : ∀ z ∈ flatHalfDisk s, ∀ w ∈ flatHalfDisk s,
      ‖iteratedFDerivWithin ℝ 2 u {v : ℂ | 0 ≤ v.im} z -
          iteratedFDerivWithin ℝ 2 u {v : ℂ | 0 ≤ v.im} w‖ ≤
        N * ‖z - w‖ ^ α) :
    let K := Metric.closedBall (0 : E) (s / 2) ∩
      {x : E | 0 ≤ x 1}
    ContDiffOn ℝ 2 (u ∘ planeComplex) K ∧
      (∀ x ∈ K, ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDerivWithin ℝ n (u ∘ planeComplex) K x‖ ≤ N) ∧
      (∀ x ∈ K, ∀ y ∈ K,
        ‖iteratedFDerivWithin ℝ 2 (u ∘ planeComplex) K x -
            iteratedFDerivWithin ℝ 2 (u ∘ planeComplex) K y‖ ≤
          N * dist x y ^ α) := by
  let K : Set E :=
    Metric.closedBall (0 : E) (s / 2) ∩ {x : E | 0 ≤ x 1}
  let Kc : Set ℂ := flatHalfDisk (s / 2)
  let HP : Set ℂ := {z : ℂ | 0 ≤ z.im}
  let T : Set ℂ := HP ∩ Metric.ball (0 : ℂ) s
  change ContDiffOn ℝ 2 (u ∘ planeComplex) K ∧
    (∀ x ∈ K, ∀ n : ℕ, n ≤ 2 →
      ‖iteratedFDerivWithin ℝ n (u ∘ planeComplex) K x‖ ≤ N) ∧
    (∀ x ∈ K, ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ 2 (u ∘ planeComplex) K x -
          iteratedFDerivWithin ℝ 2 (u ∘ planeComplex) K y‖ ≤
        N * dist x y ^ α)

  have hs2 : 0 < s / 2 := by
    linarith

  have hpre : planeComplex ⁻¹' Kc = K :=
    holder_planeComplex_preimage (s / 2)

  have hKcUD : UniqueDiffOn ℝ Kc :=
    holder_uniqueDiffOn_complex_closedHalfDisk hs2

  have hHPUD : UniqueDiffOn ℝ HP := complex_upper_uniqueDiff

  have hTUD : UniqueDiffOn ℝ T :=
    hHPUD.inter isOpen_ball

  have hKcT : Kc ⊆ T := by
    intro z hz
    change ‖z‖ ≤ s / 2 ∧ 0 ≤ z.im at hz
    change 0 ≤ z.im ∧ z ∈ Metric.ball (0 : ℂ) s
    refine ⟨hz.2, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hz.1]

  have hTflat : T ⊆ flatHalfDisk s := by
    intro z hz
    change 0 ≤ z.im ∧ z ∈ Metric.ball (0 : ℂ) s at hz
    change ‖z‖ ≤ s ∧ 0 ≤ z.im
    refine ⟨?_, hz.1⟩
    have hn : ‖z‖ < s := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz.2
    exact hn.le

  have hKcflat : Kc ⊆ flatHalfDisk s :=
    hKcT.trans hTflat

  have hTHP : T ⊆ HP := fun _ hz => hz.1

  have hCT : ContDiffOn ℝ 2 u T := by
    intro z hz
    exact (hC z (hTflat hz)).mono hTHP

  have hCKc : ContDiffOn ℝ 2 u Kc :=
    hCT.mono hKcT

  have hcomplexJets :
      ∀ (n : ℕ), n ≤ 2 → ∀ z ∈ Kc,
        iteratedFDerivWithin ℝ n u Kc z =
          iteratedFDerivWithin ℝ n u HP z := by
    intro n hn z hz
    have hCn : ContDiffOn ℝ (n : ℕ) u T :=
      hCT.of_le (by exact_mod_cast hn)
    calc
      iteratedFDerivWithin ℝ n u Kc z =
          iteratedFDerivWithin ℝ n u T z :=
        iteratedFDerivWithin_subset hKcT hKcUD hTUD hCn hz
      _ = iteratedFDerivWithin ℝ n u HP z := by
        exact iteratedFDerivWithin_inter_open isOpen_ball (hKcT hz).2

  have hpcmem : ∀ x ∈ K, planeComplex x ∈ Kc := by
    intro x hx
    have hxpre : x ∈ planeComplex ⁻¹' Kc := by
      rw [hpre]
      exact hx
    exact hxpre

  have hrealJets :
      ∀ (n : ℕ), n ≤ 2 → ∀ x ∈ K,
        iteratedFDerivWithin ℝ n (u ∘ planeComplex) K x =
          (iteratedFDerivWithin ℝ n u HP (planeComplex x)).compContinuousLinearMap
            (fun _ : Fin n =>
              planeComplex.toContinuousLinearEquiv.toContinuousLinearMap) := by
    intro n hn x hx
    have ht :=
      planeComplex.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right
        u hKcUD (hpcmem x hx) n
    change
      iteratedFDerivWithin ℝ n (u ∘ planeComplex)
          (planeComplex ⁻¹' Kc) x =
        (iteratedFDerivWithin ℝ n u Kc (planeComplex x)).compContinuousLinearMap
          (fun _ : Fin n =>
            planeComplex.toContinuousLinearEquiv.toContinuousLinearMap) at ht
    rw [hpre, hcomplexJets n hn (planeComplex x) (hpcmem x hx)] at ht
    exact ht

  have hrealNorm :
      ∀ (n : ℕ), n ≤ 2 → ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ n (u ∘ planeComplex) K x‖ =
          ‖iteratedFDerivWithin ℝ n u HP (planeComplex x)‖ := by
    intro n hn x hx
    have ht :=
      planeComplex.norm_iteratedFDerivWithin_comp_right
        u hKcUD (hpcmem x hx) n
    change
      ‖iteratedFDerivWithin ℝ n (u ∘ planeComplex)
          (planeComplex ⁻¹' Kc) x‖ =
        ‖iteratedFDerivWithin ℝ n u Kc (planeComplex x)‖ at ht
    rw [hpre, hcomplexJets n hn (planeComplex x) (hpcmem x hx)] at ht
    exact ht

  refine ⟨?_, ?_, ?_⟩
  · have ht :=
      planeComplex.toContinuousLinearEquiv.contDiffOn_comp_iff.mpr hCKc
    change ContDiffOn ℝ 2 (u ∘ planeComplex)
      (planeComplex ⁻¹' Kc) at ht
    rw [hpre] at ht
    exact ht
  · intro x hx n hn
    rw [hrealNorm n hn x hx]
    have hz : planeComplex x ∈ flatHalfDisk s :=
      hKcflat (hpcmem x hx)
    have hb := hB (planeComplex x) hz
    have hzHP : planeComplex x ∈ HP :=
      (hKcT (hpcmem x hx)).1
    interval_cases n
    · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
      linarith [
        norm_nonneg (fderivWithin ℝ u HP (planeComplex x)),
        norm_nonneg (iteratedFDerivWithin ℝ 2 u HP (planeComplex x))]
    · rw [norm_iteratedFDerivWithin_one u (hHPUD _ hzHP)]
      linarith [
        abs_nonneg (u (planeComplex x)),
        norm_nonneg (iteratedFDerivWithin ℝ 2 u HP (planeComplex x))]
    · linarith [
        abs_nonneg (u (planeComplex x)),
        norm_nonneg (fderivWithin ℝ u HP (planeComplex x))]
  · intro x hx y hy
    rw [hrealJets 2 (by decide) x hx,
      hrealJets 2 (by decide) y hy]
    have hsub :
        (iteratedFDerivWithin ℝ 2 u HP (planeComplex x)).compContinuousLinearMap
            (fun _ : Fin 2 =>
              planeComplex.toContinuousLinearEquiv.toContinuousLinearMap) -
          (iteratedFDerivWithin ℝ 2 u HP (planeComplex y)).compContinuousLinearMap
            (fun _ : Fin 2 =>
              planeComplex.toContinuousLinearEquiv.toContinuousLinearMap) =
        (iteratedFDerivWithin ℝ 2 u HP (planeComplex x) -
            iteratedFDerivWithin ℝ 2 u HP (planeComplex y)).compContinuousLinearMap
          (fun _ : Fin 2 =>
            planeComplex.toContinuousLinearEquiv.toContinuousLinearMap) := by
      ext m
      simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [hsub,
      ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]
    have hd : ‖planeComplex x - planeComplex y‖ = dist x y := by
      rw [← dist_eq_norm]
      exact planeComplex.isometry.dist_eq x y
    have hh :=
      hH (planeComplex x) (hKcflat (hpcmem x hx))
        (planeComplex y) (hKcflat (hpcmem y hy))
    change
      ‖iteratedFDerivWithin ℝ 2 u HP (planeComplex x) -
          iteratedFDerivWithin ℝ 2 u HP (planeComplex y)‖ ≤
        N * ‖planeComplex x - planeComplex y‖ ^ α at hh
    rw [hd] at hh
    exact hh

end RadialPower.SharpSchauder
