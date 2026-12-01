import DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakLaplacianRegularity

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Convolution NNReal

namespace DifferentialGeometry.Analysis

open Parabolic.Euclidean Schauder

namespace PaperPlaneCompactSchauder

local notation "E" => EuclideanSpace ℝ (Fin 2)

-- R56 WeakLaplacianRegularity private representation helpers, reproduced unchanged.
section Representation
variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem heatSup_lipschitzWith [Nontrivial V] {t : ℝ} (ht : 0 < t) (x : V) :
    LipschitzWith 1 (fun u : BoundedContinuousFunction V F => heatSup t u x) := by
  apply LipschitzWith.mk_one
  intro u v
  rw [dist_eq_norm, dist_eq_norm]
  change ‖supKernel (heatKernel t) u x - supKernel (heatKernel t) v x‖ ≤ ‖u - v‖
  rw [← supKernel_sub (heatKernel_int ht)]
  exact heatSup_contract ht (u - v) x

omit [CompleteSpace F] in
private theorem heatDuhamel_const_lipschitzWith [Nontrivial V] {t : ℝ} (ht : 0 < t) (x : V) :
    LipschitzWith ⟨t, ht.le⟩
      (fun u : BoundedContinuousFunction V F => heatDuhamel t (fun _ => u) x) := by
  have hmeas (u : BoundedContinuousFunction V F) :=
    heatSup_timeSource_aestronglyMeasurable_of_continuousOn ht.le (fun _ => u)
      (u.continuous.comp continuous_snd).continuousOn x
  have hint (u : BoundedContinuousFunction V F) :=
    heatDuhamel_int ht (fun _ => u) (K := ‖u‖₊) (fun _ _ => le_rfl) x (hmeas u)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, dist_eq_norm]
  change ‖heatDuhamel t (fun _ => u) x - heatDuhamel t (fun _ => v) x‖ ≤ t * ‖u - v‖
  have he : heatDuhamel t (fun _ => u) x - heatDuhamel t (fun _ => v) x =
      heatDuhamel t (fun _ => u - v) x := by
    unfold heatDuhamel
    rw [← intervalIntegral.integral_sub (hint u) (hint v)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ t by simp [ae_iff, measure_singleton]] with s hst hs
    rw [uIoc_of_le ht.le] at hs
    exact (supKernel_sub (heatKernel_int (sub_pos.mpr (lt_of_le_of_ne hs.2 hst))) u v x).symm
  rw [he]
  exact heatDuhamel_norm ht (fun _ => u - v) (K := ‖u - v‖₊) (fun _ _ => le_rfl) x (hmeas _)

private theorem eq_heatSup_sub_heatDuhamel_of_weak_laplacian [Nontrivial V]
    (u g : BoundedContinuousFunction V F) (hcu : HasCompactSupport (u : V → F))
    (hg : UniformContinuous (g : V → F))
    (hw : ∀ φ : V → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ y, Laplacian.laplacian φ y • u y) = ∫ y, φ y • g y)
    {t : ℝ} (ht : 0 < t) (x : V) :
    u x = heatSup t u x - heatDuhamel t (fun _ => g) x := by
  let φ (n : ℕ) : ContDiffBump (0 : V) :=
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  let v (n : ℕ) : V → F := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u
  have hvc (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      u.continuous.locallyIntegrable
  have hv2 (n : ℕ) : ContDiff ℝ 2 (v n) :=
    (hvc n).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hcs (n : ℕ) : HasCompactSupport (v n) :=
    (φ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcu
  let un (n : ℕ) : BoundedContinuousFunction V F :=
    (⟨⟨v n, (hv2 n).continuous⟩, hcs n⟩ : CompactlySupportedContinuousMap V F).toBoundedContinuousFunction
  have hgc (n : ℕ) : Continuous (Laplacian.laplacian (v n)) :=
    continuous_iff_continuousAt.mpr (fun _ => (hv2 n).contDiffAt.continuousAt_laplacian)
  have hcg (n : ℕ) : HasCompactSupport (Laplacian.laplacian (v n)) :=
    (hcs n).of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset _)
  let gn (n : ℕ) : BoundedContinuousFunction V F :=
    (⟨⟨Laplacian.laplacian (v n), hgc n⟩, hcg n⟩ :
      CompactlySupportedContinuousMap V F).toBoundedContinuousFunction
  have hge (n : ℕ) : (gn n : V → F) =
      (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g := by
    funext y
    exact laplacian_convolution_of_weak_laplacian u.continuous.locallyIntegrable hw
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed y
  have hr : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hun : Tendsto un atTop (𝓝 u) :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      (ContDiffBump.tendstoUniformly_normed_convolution hr (hcu.uniformContinuous_of_continuous u.continuous))
  have hgn : Tendsto gn atTop (𝓝 g) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    simpa only [hge] using ContDiffBump.tendstoUniformly_normed_convolution hr hg
  have hid (n : ℕ) : un n x = heatSup t (un n) x - heatDuhamel t (fun _ => gn n) x :=
    eq_heatSup_sub_heatDuhamel_of_laplacian_eq (un n) (gn n) (hv2 n) (hcs n) (fun _ => rfl) ht x
  apply tendsto_nhds_unique
    ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hun).tendsto_at x)
  have htend := ((heatSup_lipschitzWith ht x).continuous.tendsto u |>.comp hun).sub
    ((heatDuhamel_const_lipschitzWith ht x).continuous.tendsto g |>.comp hgn)
  exact htend.congr (fun n => (hid n).symm)


end Representation

private def heatSupConstant : ℝ≥0 :=
  ∑ _β : Fin 2 → Fin (Module.finrank ℝ E),
    (2 * Real.toNNReal (heatC2 E) +
      Real.toNNReal ((heatScale 1)⁻¹ * heatC3 E))

private theorem heatSupHessianHolderConst_le
    (f : BoundedContinuousFunction E ℝ) {M : ℝ≥0}
    (hf : ‖f‖ ≤ (M : ℝ)) :
    heatSupHessianHolderConst (V := E) 1 f ≤ M * heatSupConstant := by
  have hnorm : Real.toNNReal ‖f‖ ≤ M := by
    simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hf
  have hmul (a : ℝ) : Real.toNNReal (‖f‖ * a) ≤ M * Real.toNNReal a := by
    rw [Real.toNNReal_mul (norm_nonneg f)]
    exact mul_le_mul_of_nonneg_right hnorm (by positivity)
  unfold heatSupHessianHolderConst heatSupConstant
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro β hβ
  simp only [heatD2SupHolderConst, inv_one, one_mul, mul_one]
  rw [mul_comm (heatC2 E) ‖f‖,
    mul_assoc ‖f‖ (heatScale 1)⁻¹ (heatC3 E), mul_add]
  apply max_le
  · calc
      2 * Real.toNNReal (‖f‖ * heatC2 E)
          ≤ 2 * (M * Real.toNNReal (heatC2 E)) :=
        mul_le_mul_of_nonneg_left (hmul (heatC2 E)) (by positivity)
      _ = M * (2 * Real.toNNReal (heatC2 E)) := mul_left_comm _ _ _
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · exact (hmul ((heatScale 1)⁻¹ * heatC3 E)).trans
      (le_add_of_nonneg_left (by positivity))

/-- The planar compact whole-space Schauder estimate with a constant
chosen before the solution, forcing, and their bounds. -/
theorem exists_planar_compact_schauder_constant
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (u g : E → ℝ) (M H : ℝ≥0),
        Continuous u → HasCompactSupport u →
        (∀ x, ‖u x‖ ≤ (M : ℝ)) →
        (∀ x, ‖g x‖ ≤ (M : ℝ)) →
        HolderWith H α g →
        (∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          (∫ y, Laplacian.laplacian φ y • u y) = ∫ y, φ y • g y) →
        ContDiff ℝ 2 u ∧
          HolderWith (C * (M + H)) α (iteratedFDeriv ℝ 2 u) := by
  let A := heatSupConstant
  let D : ℝ≥0 → ℝ≥0 → ℝ≥0 :=
    fun K B => heatDuhamelConstSchauderConst (V := E) α K B 1
  refine ⟨A + D 1 0 + D 0 1 + 1, by positivity, ?_⟩
  intro u g M H hu hcu huM hgM hg hw
  let ub : BoundedContinuousFunction E ℝ :=
    (⟨⟨u, hu⟩, hcu⟩ : CompactlySupportedContinuousMap E ℝ).toBoundedContinuousFunction
  let gb : BoundedContinuousFunction E ℝ :=
    ⟨⟨g, hg.continuous hα⟩, ⟨2 * (M : ℝ), fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hgM x, hgM y])⟩⟩
  have hub : ‖ub‖ ≤ (M : ℝ) :=
    (BoundedContinuousFunction.norm_le M.2).mpr huM
  have hgb : ‖gb‖ ≤ (M : ℝ) :=
    (BoundedContinuousFunction.norm_le M.2).mpr hgM
  have he : u = (fun x => heatSup 1 ub x) - heatDuhamel 1 (fun _ => gb) := by
    funext x
    exact eq_heatSup_sub_heatDuhamel_of_weak_laplacian ub gb hcu
      (hg.uniformContinuous hα) hw zero_lt_one x
  have hheat2 := heatSup_contDiff_two (t := 1) zero_lt_one ub
  have hduh2 := heatDuhamel_const_contDiff_two hα (t := 1) zero_lt_one gb hg
  have hheat := heatSup_iteratedFDeriv_two_holder hα1.le (t := 1) zero_lt_one ub
  have hduh := topSpatialJet_holderWith_restrict
    (heatDuhamel_const_schauder_estimate hα hα1 (S := 2) (T := 1)
      zero_lt_one (by norm_num) gb (B := M) hgb hg)
  have hduh' : HolderWith (D H M) α
      (iteratedFDeriv ℝ 2 (heatDuhamel 1 (fun _ => gb))) := by
    intro x y
    exact hduh ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
  have hlinear : D H M = H * D 1 0 + M * D 0 1 := by
    calc
      D H M = D H 0 + D 0 M := by
        simpa only [add_zero, zero_add] using
          (heatDuhamelConstSchauderConst_add (V := E) hα1 H 0 0 M
            (T := 1) zero_le_one)
      _ = H * D 1 0 + M * D 0 1 := by
        congr 1
        · simpa only [mul_one, mul_zero] using
            (heatDuhamelConstSchauderConst_nnreal_mul (V := E) α H 1 0 1)
        · simpa only [mul_one, mul_zero] using
            (heatDuhamelConstSchauderConst_nnreal_mul (V := E) α M 0 1 1)
  have hM : M ≤ M + H := le_add_of_nonneg_right (by positivity)
  have hH : H ≤ M + H := le_add_of_nonneg_left (by positivity)
  have hbound :
      heatSupHessianHolderConst (V := E) 1 ub + D H M ≤
        (A + D 1 0 + D 0 1 + 1) * (M + H) := by
    rw [hlinear]
    calc
      _ ≤ M * A + (H * D 1 0 + M * D 0 1) :=
        add_le_add (heatSupHessianHolderConst_le ub hub) le_rfl
      _ ≤ (M + H) * A + ((M + H) * D 1 0 + (M + H) * D 0 1) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hM (by positivity))
          (add_le_add (mul_le_mul_of_nonneg_right hH (by positivity))
            (mul_le_mul_of_nonneg_right hM (by positivity)))
      _ = (A + D 1 0 + D 0 1) * (M + H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (by positivity)
  rw [he]
  refine ⟨hheat2.sub hduh2, ?_⟩
  rw [iteratedFDeriv_sub hheat2 hduh2]
  exact (holderWith_sub hheat hduh').mono hbound

end PaperPlaneCompactSchauder

end DifferentialGeometry.Analysis
