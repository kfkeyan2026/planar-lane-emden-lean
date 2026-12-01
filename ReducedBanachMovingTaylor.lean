import TransportUniformMovingEvaluation

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Set Filter
open scoped Topology

namespace RadialPower.ReducedEquations

theorem uniform_taylor_moving_evaluation_banach
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set E) (H : ℝ → E → F) (D : E → F)
    (X : ℝ → E) (v : E)
    (hX : HasDerivAt X v 0)
    (hXS : ∀ᶠ t in 𝓝 (0 : ℝ), X t ∈ S)
    (hH0 : DifferentiableAt ℝ (H 0) (X 0))
    (hD : ContinuousWithinAt D S (X 0))
    (hT : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ S,
        ‖H t x - H 0 x - t • D x‖ ≤ ε * |t|) :
    HasDerivAt (fun t => H t (X t))
      (D (X 0) + fderiv ℝ (H 0) (X 0) v) 0 := by
  let Z : ℝ → F := fun t => H t (X t) - H 0 (X t)
  have hZ0 : Z 0 = 0 := by
    simp [Z]
  have hXt : Tendsto X (𝓝 (0 : ℝ)) (𝓝[S] (X 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hX.continuousAt.tendsto, hXS⟩
  have hDt : Tendsto (fun t => D (X t))
      (𝓝 (0 : ℝ)) (𝓝 (D (X 0))) :=
    hD.tendsto.comp hXt
  have hDdiff : Tendsto (fun t => ‖D (X t) - D (X 0)‖)
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using
      (hDt.sub (tendsto_const_nhds (x := D (X 0)))).norm
  have hZ : HasDerivAt Z (D (X 0)) 0 := by
    apply hasDerivAt_iff_isLittleO.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    have hsmall :
        ∀ᶠ t in 𝓝 (0 : ℝ),
          ‖D (X t) - D (X 0)‖ < ε / 2 :=
      hDdiff.eventually (Iio_mem_nhds hhalf)
    filter_upwards [hT (ε / 2) hhalf, hXS, hsmall]
      with t ht hts hds
    have hrem :
        ‖H t (X t) - H 0 (X t) - t • D (X t)‖ ≤
          (ε / 2) * |t| :=
      ht (X t) hts
    have hvar :
        ‖t • (D (X t) - D (X 0))‖ ≤ (ε / 2) * |t| := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |t| * ‖D (X t) - D (X 0)‖ ≤ |t| * (ε / 2) :=
          mul_le_mul_of_nonneg_left (le_of_lt hds) (abs_nonneg t)
        _ = (ε / 2) * |t| := mul_comm _ _
    have hbound : ‖Z t - t • D (X 0)‖ ≤ ε * |t| := by
      calc
        ‖Z t - t • D (X 0)‖ =
            ‖(H t (X t) - H 0 (X t) - t • D (X t)) +
              t • (D (X t) - D (X 0))‖ := by
                congr 1
                dsimp [Z]
                rw [smul_sub]
                abel
        _ ≤ ‖H t (X t) - H 0 (X t) - t • D (X t)‖ +
              ‖t • (D (X t) - D (X 0))‖ :=
          norm_add_le _ _
        _ ≤ (ε / 2) * |t| + (ε / 2) * |t| :=
          add_le_add hrem hvar
        _ = ε * |t| := by ring
    simpa only [hZ0, sub_zero, Real.norm_eq_abs] using hbound
  have hchain :
      HasDerivAt (fun t => H 0 (X t))
        (fderiv ℝ (H 0) (X 0) v) 0 :=
    hH0.hasFDerivAt.comp_hasDerivAt 0 hX
  have hsum := hZ.add hchain
  simp only [Pi.add_def] at hsum
  have hfun :
      (fun t => Z t + H 0 (X t)) = (fun t => H t (X t)) := by
    funext t
    dsimp [Z]
    abel
  rw [hfun] at hsum
  exact hsum

end RadialPower.ReducedEquations
