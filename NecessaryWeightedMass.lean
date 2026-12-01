import NecessaryMassTightness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open Set Filter Metric MeasureTheory
open scoped Topology

namespace RadialPower.LocalDefects

private lemma abs_setIntegral_le_mul
    (e f : E → ℝ) (c : ℝ) (s : Set E)
    (he : Integrable e) (hf : Integrable f)
    (hbound : ∀ x, |e x| ≤ c * f x) :
    |∫ x in s, e x| ≤ c * ∫ x in s, f x := by
  calc
    |∫ x in s, e x| ≤ ∫ x in s, |e x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x in s, c * f x :=
      integral_mono_ae he.abs.integrableOn (hf.const_mul c).integrableOn
        (Filter.Eventually.of_forall hbound)
    _ = c * ∫ x in s, f x := by
      rw [integral_const_mul]

theorem weighted_mass_of_tightness
    (f w : ℕ → E → ℝ) (m C : ℝ)
    (hC : 0 ≤ C)
    (hfi : ∀ n, Integrable (f n))
    (hfn : ∀ n x, 0 ≤ f n x)
    (hwfi : ∀ n, Integrable (fun x => w n x * f n x))
    (hw : ∀ n x, f n x ≠ 0 → 0 ≤ w n x ∧ w n x ≤ C)
    (hm : Tendsto (fun n => ∫ x, f n x) atTop (nhds m))
    (htight : ∀ ε : ℝ, 0 < ε →
      ∃ K : ℝ, 0 < K ∧
        ∀ᶠ n in atTop, (∫ x in (closedBall (0 : E) K)ᶜ, f n x) ≤ ε)
    (hwloc : ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : E) K, |w n x - 1| < ε) :
    Tendsto (fun n => ∫ x, w n x * f n x) atTop (nhds m) := by
  let M : ℝ := max m 1 + 1
  have hM : 0 < M := by
    dsimp [M]
    have := le_max_right m (1 : ℝ)
    linarith
  have hmM : m < M := by
    dsimp [M]
    have := le_max_left m (1 : ℝ)
    linarith
  have hmass : ∀ᶠ n in atTop, (∫ x, f n x) ≤ M :=
    (hm.eventually (Iio_mem_nhds hmM)).mono
      (fun _ hn => le_of_lt hn)

  let e : ℕ → E → ℝ := fun n x => (w n x - 1) * f n x
  have he : ∀ n, Integrable (e n) := by
    intro n
    apply ((hwfi n).sub (hfi n)).congr
    filter_upwards [] with x
    dsimp [e]
    ring
  have hglobal : ∀ n x, |e n x| ≤ (C + 1) * f n x := by
    intro n x
    by_cases hx : f n x = 0
    · simp [e, hx]
    · obtain ⟨hw0, hwC⟩ := hw n x hx
      have habs : |w n x - 1| ≤ C + 1 := by
        apply abs_le.mpr
        constructor <;> linarith
      dsimp [e]
      rw [abs_mul, abs_of_nonneg (hfn n x)]
      exact mul_le_mul_of_nonneg_right habs (hfn n x)

  have herr : Tendsto (fun n => ∫ x, e n x) atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hD : 0 < C + 1 := by linarith
    let δ : ℝ := ε / (4 * (C + 1))
    let η : ℝ := ε / (4 * M)
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    have hη : 0 < η := by
      dsimp [η]
      positivity
    obtain ⟨K, hK, htail⟩ := htight δ hδ
    have hlocal := hwloc K hK η hη
    have hηM : η * M = ε / 4 := by
      dsimp [η]
      field_simp
    have hDδ : (C + 1) * δ = ε / 4 := by
      dsimp [δ]
      field_simp
    filter_upwards [hmass, htail, hlocal] with n hnMass hnTail hnLocal
    have hcore :
        |∫ x in closedBall (0 : E) K, e n x| ≤
          η * ∫ x in closedBall (0 : E) K, f n x := by
      calc
        |∫ x in closedBall (0 : E) K, e n x| ≤
            ∫ x in closedBall (0 : E) K, |e n x| :=
          abs_integral_le_integral_abs
        _ ≤ ∫ x in closedBall (0 : E) K, η * f n x := by
          apply integral_mono_ae (he n).abs.integrableOn
            ((hfi n).const_mul η).integrableOn
          filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
          dsimp [e]
          rw [abs_mul, abs_of_nonneg (hfn n x)]
          exact mul_le_mul_of_nonneg_right
            (le_of_lt (hnLocal x hx)) (hfn n x)
        _ = η * ∫ x in closedBall (0 : E) K, f n x := by
          rw [integral_const_mul]
    have hcoreMass :
        (∫ x in closedBall (0 : E) K, f n x) ≤ M :=
      (setIntegral_le_integral (hfi n)
        (Filter.Eventually.of_forall (hfn n))).trans hnMass
    have htailError :
        |∫ x in (closedBall (0 : E) K)ᶜ, e n x| ≤
          (C + 1) * δ :=
      (abs_setIntegral_le_mul (e n) (f n) (C + 1)
        (closedBall (0 : E) K)ᶜ (he n) (hfi n) (hglobal n)).trans
        (mul_le_mul_of_nonneg_left hnTail (le_of_lt hD))
    have herror : |∫ x, e n x| ≤ ε / 2 := by
      calc
        |∫ x, e n x| =
            |(∫ x in closedBall (0 : E) K, e n x) +
              (∫ x in (closedBall (0 : E) K)ᶜ, e n x)| :=
          congrArg abs
            (integral_add_compl measurableSet_closedBall (he n)).symm
        _ ≤ |∫ x in closedBall (0 : E) K, e n x| +
              |∫ x in (closedBall (0 : E) K)ᶜ, e n x| :=
          abs_add_le _ _
        _ ≤ η * M + (C + 1) * δ :=
          add_le_add
            (hcore.trans
              (mul_le_mul_of_nonneg_left hcoreMass (le_of_lt hη)))
            htailError
        _ = ε / 2 := by rw [hηM, hDδ]; ring
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt herror (by linarith)

  have hsum :
      Tendsto (fun n => (∫ x, f n x) + (∫ x, e n x))
        atTop (nhds m) := by
    simpa only [add_zero] using hm.add herr
  apply hsum.congr'
  filter_upwards [] with n
  have heq : e n = fun x => w n x * f n x - f n x := by
    funext x
    dsimp [e]
    ring
  rw [heq, integral_sub (hwfi n) (hfi n)]
  ring

end RadialPower.LocalDefects
