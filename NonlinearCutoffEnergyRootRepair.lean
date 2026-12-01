import ProjectionBoundaryCutoffH01
import ProjectionPoissonAETransfer
import ProjectionPoissonEnergyNorm
import ProjectionCompactHigherNorm
import ProjectionDifferenceCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RadialPower.Residual.Spatial

open ProjectionBoundaryRegularity ProjectionBoundaryGeometry ProjectionWeak

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A smooth compact cutoff preserves the genuine zero trace, including
when its support crosses the boundary. -/
theorem nonlinear_cutoff_memH01
    {Ω : Set E} (hΩ : IsOpen Ω) {u η : E → ℝ}
    (hu : DeGiorgi.MemH01 u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hc : HasCompactSupport η) :
    DeGiorgi.MemH01 (fun x => η x * u x) Ω := by
  have hz :=
    compact_smooth_cutoff_zero_extension_memH01
      hΩ hΩ hu hη hc inter_subset_right
  apply memH01_of_ae hz
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  simp only [Set.indicator_of_mem hx]

theorem cutoff_poisson_w12_of_local_sup_uniform
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f u : E → ℝ, IsH01Poisson Ω f u →
        ∀ a : ℝ, 0 ≤ a →
          (∀ x ∈ Ω, |u x| ≤ a) →
          (∀ x ∈ Ω ∩ tsupport η, |f x| ≤ a) →
          DeGiorgi.MemH01 (fun x => η x * u x) Ω ∧
          ∀ w : DeGiorgi.MemW1pWitness 2 (fun x => η x * u x) Ω,
            w12Size w ≤ C * a := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  let d₀ : E → ℝ :=
    fun x => (fderiv ℝ η x) (EuclideanSpace.single (0 : Fin 2) 1)
  let d₁ : E → ℝ :=
    fun x => (fderiv ℝ η x) (EuclideanSpace.single (1 : Fin 2) 1)
  have hd₀ : Continuous d₀ :=
    (hη1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₁ : Continuous d₁ :=
    (hη1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ :=
    hη.continuous.bounded_above_of_compact_support hc
  obtain ⟨N₀, hN₀⟩ :=
    hd₀.bounded_above_of_compact_support
      (hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single (0 : Fin 2) 1))
  obtain ⟨N₁, hN₁⟩ :=
    hd₁.bounded_above_of_compact_support
      (hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single (1 : Fin 2) 1))
  let B : ℝ := |M| + |N₀| + |N₁| + 1
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hηB (x : E) : |η x| ≤ B := by
    have hx : |η x| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM x
    have := le_abs_self M
    have := abs_nonneg N₀
    have := abs_nonneg N₁
    dsimp [B]
    linarith
  have hd₀B (x : E) : |d₀ x| ≤ B := by
    have hx : |d₀ x| ≤ N₀ := by
      simpa only [Real.norm_eq_abs] using hN₀ x
    have := le_abs_self N₀
    have := abs_nonneg M
    have := abs_nonneg N₁
    dsimp [B]
    linarith
  have hd₁B (x : E) : |d₁ x| ≤ B := by
    have hx : |d₁ x| ≤ N₁ := by
      simpa only [Real.norm_eq_abs] using hN₁ x
    have := le_abs_self N₁
    have := abs_nonneg M
    have := abs_nonneg N₀
    dsimp [B]
    linarith
  have hsquare {z t : ℝ} (ht : 0 ≤ t) (hz : |z| ≤ t) :
      z ^ 2 ≤ t ^ 2 := by
    have habs := abs_nonneg z
    have heq : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let V : ℝ := (volume Ω).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let K : ℝ := 3 * B ^ 2 * (V + 1) + 1
  have hK : 1 ≤ K := by
    dsimp [K]
    have hh : 0 ≤ 3 * B ^ 2 * (V + 1) := by positivity
    linarith
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hcoeff : 3 * B ^ 2 * V ≤ K ^ 2 := by
    have hBK : 3 * B ^ 2 * V ≤ K := by
      dsimp [K]
      nlinarith [sq_nonneg B]
    have hKK : K ≤ K ^ 2 := by
      nlinarith
    exact hBK.trans hKK
  obtain ⟨D, hD, hDbound⟩ := exists_h01_w12_bound hΩ hb
  refine ⟨D * K, mul_pos hD hKpos, ?_⟩
  intro f u hp a ha hua hfa
  let wu : DeGiorgi.MemW1pWitness 2 u Ω := hp.1.1.someWitness
  let w₁ : DeGiorgi.MemW1pWitness 2 (fun x => η x * u x) Ω :=
    compactC1MultiplyWitness hΩ wu hη1 hc
  let w₂ :
      DeGiorgi.MemW1pWitness 2 (fun x => η x * (η x * u x)) Ω :=
    compactC1MultiplyWitness hΩ w₁ hη1 hc
  have hcut : DeGiorgi.MemH01 (fun x => η x * u x) Ω :=
    nonlinear_cutoff_memH01 hΩ hp.1 hη hc
  have htest : DeGiorgi.MemH01 (fun x => η x * (η x * u x)) Ω :=
    nonlinear_cutoff_memH01 hΩ hcut hη hc
  obtain ⟨hsource, hpoisson⟩ :=
    hp.2 wu (fun x => η x * (η x * u x)) htest w₂
  let r : E → ℝ := fun x => u x ^ 2 * (d₀ x ^ 2 + d₁ x ^ 2)
  have hgrad₁ (x : E) (i : Fin 2) :
      w₁.weakGrad x i =
        η x * wu.weakGrad x i +
          (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x :=
    compactC1MultiplyWitness_gradient hΩ wu hη1 hc x i
  have hgrad₂ (x : E) (i : Fin 2) :
      w₂.weakGrad x i =
        η x * w₁.weakGrad x i +
          (fderiv ℝ η x) (EuclideanSpace.single i 1) * (η x * u x) :=
    compactC1MultiplyWitness_gradient hΩ w₁ hη1 hc x i
  have hid (x : E) :
      ⟪w₁.weakGrad x, w₁.weakGrad x⟫_ℝ =
        ⟪wu.weakGrad x, w₂.weakGrad x⟫_ℝ + r x := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, hgrad₂, hgrad₁]
    dsimp only [r,d₀,d₁]
    ring
  have hi₁ :
      Integrable (fun x => ⟪w₁.weakGrad x, w₁.weakGrad x⟫_ℝ)
        (volume.restrict Ω) :=
    ProjectionBoundaryRegularity.inner_integrable w₁.weakGrad_memLp w₁.weakGrad_memLp
  have hi₂ :
      Integrable (fun x => ⟪wu.weakGrad x, w₂.weakGrad x⟫_ℝ)
        (volume.restrict Ω) :=
    ProjectionBoundaryRegularity.inner_integrable wu.weakGrad_memLp w₂.weakGrad_memLp
  have hir : Integrable r (volume.restrict Ω) := by
    convert hi₁.sub hi₂ using 1
    funext x
    have := hid x
    simp only [Pi.sub_apply]
    linarith
  have henergy :
      ‖DeGiorgi.gradLpOfWitness w₁‖ ^ 2 =
        (∫ x in Ω, f x * (η x * (η x * u x))) +
          ∫ x in Ω, r x := by
    calc
      ‖DeGiorgi.gradLpOfWitness w₁‖ ^ 2 =
          ∫ x in Ω, ⟪w₁.weakGrad x, w₁.weakGrad x⟫_ℝ := by
            rw [← gradient_L2_pairing]
            exact (real_inner_self_eq_norm_sq _).symm
      _ = (∫ x in Ω, ⟪wu.weakGrad x, w₂.weakGrad x⟫_ℝ) +
          ∫ x in Ω, r x := by
            rw [← integral_add hi₂ hir]
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hid
      _ = _ := by rw [hpoisson]
  have hsource_bound :
      (∫ x in Ω, f x * (η x * (η x * u x))) ≤
        V * (B ^ 2 * a ^ 2) := by
    calc
      (∫ x in Ω, f x * (η x * (η x * u x))) ≤
          ∫ _x in Ω, B ^ 2 * a ^ 2 := by
            apply integral_mono_ae hsource (integrable_const _)
            filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
            by_cases hs : x ∈ tsupport η
            · have hfx := hfa x ⟨hx, hs⟩
              have hux := hua x hx
              calc
                f x * (η x * (η x * u x)) ≤
                    |f x * (η x * (η x * u x))| := le_abs_self _
                _ = |f x| * |η x| * |η x| * |u x| := by
                    simp only [abs_mul]
                    ring
                _ ≤ a * B * B * a := by
                    gcongr <;> first | exact hfx | exact hηB x
                _ = B ^ 2 * a ^ 2 := by ring
            · have hz : η x = 0 := image_eq_zero_of_notMem_tsupport hs
              simp only [hz, zero_mul, mul_zero]
              positivity
      _ = V * (B ^ 2 * a ^ 2) := by
          simp [V, integral_const, MeasureTheory.Measure.real, smul_eq_mul]
  have hr_bound :
      (∫ x in Ω, r x) ≤ V * (2 * B ^ 2 * a ^ 2) := by
    calc
      (∫ x in Ω, r x) ≤ ∫ _x in Ω, 2 * B ^ 2 * a ^ 2 := by
        apply integral_mono_ae hir (integrable_const _)
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
        have hu₂ := hsquare ha (hua x hx)
        have hd₀₂ := hsquare hB.le (hd₀B x)
        have hd₁₂ := hsquare hB.le (hd₁B x)
        change u x ^ 2 * (d₀ x ^ 2 + d₁ x ^ 2) ≤ _
        calc
          u x ^ 2 * (d₀ x ^ 2 + d₁ x ^ 2) ≤
              a ^ 2 * (B ^ 2 + B ^ 2) :=
            mul_le_mul hu₂ (add_le_add hd₀₂ hd₁₂)
              (by positivity) (by positivity)
          _ = 2 * B ^ 2 * a ^ 2 := by ring
      _ = V * (2 * B ^ 2 * a ^ 2) := by
        simp [V, integral_const, MeasureTheory.Measure.real, smul_eq_mul]
  have hnorm_sq :
      ‖DeGiorgi.gradLpOfWitness w₁‖ ^ 2 ≤
        (3 * B ^ 2 * V) * a ^ 2 := by
    rw [henergy]
    nlinarith [hsource_bound, hr_bound]
  have hnorm_sq' :
      ‖DeGiorgi.gradLpOfWitness w₁‖ ^ 2 ≤ (K * a) ^ 2 := by
    calc
      ‖DeGiorgi.gradLpOfWitness w₁‖ ^ 2 ≤
          (3 * B ^ 2 * V) * a ^ 2 := hnorm_sq
      _ ≤ K ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg a)
      _ = (K * a) ^ 2 := by ring
  have hnorm : ‖DeGiorgi.gradLpOfWitness w₁‖ ≤ K * a := by
    have hKa : 0 ≤ K * a := mul_nonneg hKpos.le ha
    have hn := norm_nonneg (DeGiorgi.gradLpOfWitness w₁)
    nlinarith
  refine ⟨hcut, ?_⟩
  intro w
  calc
    w12Size w = w12Size w₁ := w12Size_witness_eq hΩ w w₁
    _ ≤ D * ‖DeGiorgi.gradLpOfWitness w₁‖ :=
      hDbound (fun x => η x * u x) hcut w₁
    _ ≤ D * (K * a) := mul_le_mul_of_nonneg_left hnorm hD.le
    _ = (D * K) * a := by ring

end RadialPower.Residual.Spatial
