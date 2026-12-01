import LinearDistributionC1Classical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace PlanarPDE.NormalizedBoundary

open RadialPower.ProjectedLinear
open RadialPower.SignedGreen
open RadialPower.ProjectionWeak

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem local_continuous_distribution_C1_classical
    {A : Set Plane} (hA : IsOpen A)
    {u f : Plane → ℝ}
    (hu : Continuous u)
    (hf : ContDiffOn ℝ 1 f A)
    (hd : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ A →
      (∫ x in A, u x * Laplacian.laplacian φ x) =
        -(∫ x in A, f x * φ x)) :
    ContDiffOn ℝ 2 u A ∧
      ∀ x ∈ A, -Laplacian.laplacian u x = f x := by
  have hpoint (x : Plane) (hx : x ∈ A) :
      ContDiffAt ℝ 2 u x ∧ -Laplacian.laplacian u x = f x := by
    obtain ⟨r, hr, hrA, N, hN, hNe⟩ :=
      local_C1_poisson_particular hA hf hx
    let B : Set Plane := ball x r
    have hBA : B ⊆ A := hrA
    have hw : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ →
        HasCompactSupport φ → tsupport φ ⊆ B →
        (∫ y in B, (u y - N y) * Laplacian.laplacian φ y) = 0 := by
      intro φ hφ hc hs
      have ht : DeGiorgi.IsSmoothTestOn B φ := ⟨hφ, hc, hs⟩
      have hLzero (y : Plane) (hy : y ∉ B) :
          Laplacian.laplacian φ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h =>
          hy (hs (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ h)))
      have hzero (y : Plane) (hy : y ∉ B) : φ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
      have hLu :
          (∫ y in A, u y * Laplacian.laplacian φ y) =
            ∫ y in B, u y * Laplacian.laplacian φ y := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy => by
              rw [hLzero y (fun hz => hy (hBA hz)), mul_zero]),
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy => by rw [hLzero y hy, mul_zero])]
      have hRf :
          (∫ y in A, f y * φ y) = ∫ y in B, f y * φ y := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy => by
              rw [hzero y (fun hz => hy (hBA hz)), mul_zero]),
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy => by rw [hzero y hy, mul_zero])]
      have hUd :
          (∫ y in B, u y * Laplacian.laplacian φ y) =
            -(∫ y in B, f y * φ y) := by
        have hdist := hd φ hφ hc (hs.trans hBA)
        rw [hLu, hRf] at hdist
        exact hdist
      let wN : DeGiorgi.MemW1pWitness 2 N B :=
        contDiffWitness isOpen_ball isBounded_ball
          (hN.of_le (by norm_num))
      have h1 :=
        weak_witness_laplacian_distribution isOpen_ball isBounded_ball wN ht
      have h2 :=
        witness_laplacian_test isOpen_ball isBounded_ball hN wN ht
      have hi :
          (∫ y in B, (-Laplacian.laplacian N y) * φ y) =
            ∫ y in B, f y * φ y := by
        apply setIntegral_congr_fun measurableSet_ball
        intro y hy
        exact congrArg (fun a : ℝ => a * φ y) (hNe hy)
      have hNd :
          (∫ y in B, N y * Laplacian.laplacian φ y) =
            -(∫ y in B, f y * φ y) := by
        rw [hi] at h2
        linarith
      have hLc : Continuous (Laplacian.laplacian φ) :=
        continuous_iff_continuousAt.mpr (fun _ =>
          (hφ.of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞)).contDiffAt.continuousAt_laplacian)
      have hiL :=
        continuous_memLp_two_bounded isOpen_ball
          (isBounded_ball (x := x) (r := r)) hLc
      have hiu :
          IntegrableOn (fun y => u y * Laplacian.laplacian φ y) B :=
        (continuous_memLp_two_bounded isOpen_ball isBounded_ball hu).integrable_mul hiL
      have hiN :
          IntegrableOn (fun y => N y * Laplacian.laplacian φ y) B :=
        (continuous_memLp_two_bounded isOpen_ball isBounded_ball
          hN.continuous).integrable_mul hiL
      simp_rw [sub_mul]
      rw [integral_sub hiu hiN, hUd, hNd, sub_self]
    have hH :=
      continuous_weak_harmonicAt isOpen_ball (hu.sub hN.continuous)
        hw (mem_ball_self hr)
    have huc : ContDiffAt ℝ 2 u x := by
      have hh := hH.1.add hN.contDiffAt
      simpa only [Pi.sub_apply, sub_add_cancel] using hh
    refine ⟨huc, ?_⟩
    have hz := hH.2.eq_of_nhds
    change Laplacian.laplacian (u - N) x = 0 at hz
    rw [huc.laplacian_sub hN.contDiffAt] at hz
    have hn := hNe (mem_ball_self hr)
    linarith
  exact ⟨fun x hx => (hpoint x hx).1.contDiffWithinAt,
    fun x hx => (hpoint x hx).2⟩

end PlanarPDE.NormalizedBoundary
