import LinearNeumannSeries

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace RadialPower.SharpInverse

variable {X : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem series_add (T : X →L[ℝ] X) (hT : ‖T‖ < 1)
    (a b : X) :
    RadialPower.ProjectedLinear.neumannSeries T (a + b) =
      RadialPower.ProjectedLinear.neumannSeries T a +
        RadialPower.ProjectedLinear.neumannSeries T b := by
  symm
  apply RadialPower.ProjectedLinear.neumannSeries_unique hT
  calc
    RadialPower.ProjectedLinear.neumannSeries T a +
        RadialPower.ProjectedLinear.neumannSeries T b =
        (a + T (RadialPower.ProjectedLinear.neumannSeries T a)) +
          (b + T (RadialPower.ProjectedLinear.neumannSeries T b)) :=
      congrArg₂ (fun x y : X => x + y)
        (RadialPower.ProjectedLinear.neumannSeries_eq hT a)
        (RadialPower.ProjectedLinear.neumannSeries_eq hT b)
    _ = (a + b) +
        T (RadialPower.ProjectedLinear.neumannSeries T a +
          RadialPower.ProjectedLinear.neumannSeries T b) := by
      rw [T.map_add]
      abel

private theorem series_smul (T : X →L[ℝ] X) (hT : ‖T‖ < 1)
    (c : ℝ) (a : X) :
    RadialPower.ProjectedLinear.neumannSeries T (c • a) =
      c • RadialPower.ProjectedLinear.neumannSeries T a := by
  symm
  apply RadialPower.ProjectedLinear.neumannSeries_unique hT
  calc
    c • RadialPower.ProjectedLinear.neumannSeries T a =
        c • (a + T (RadialPower.ProjectedLinear.neumannSeries T a)) :=
      congrArg (fun x : X => c • x)
        (RadialPower.ProjectedLinear.neumannSeries_eq hT a)
    _ = c • a +
        T (c • RadialPower.ProjectedLinear.neumannSeries T a) := by
      simp only [smul_add, T.map_smul]

private theorem series_bound (T : X →L[ℝ] X)
    (hsmall : ‖T‖ ≤ (1 / 2 : ℝ)) (a : X) :
    ‖RadialPower.ProjectedLinear.neumannSeries T a‖ ≤ 2 * ‖a‖ := by
  have hT : ‖T‖ < 1 := by linarith
  have hn :
      ‖RadialPower.ProjectedLinear.neumannSeries T a‖ ≤
        ‖a‖ + ‖T‖ *
          ‖RadialPower.ProjectedLinear.neumannSeries T a‖ := by
    calc
      ‖RadialPower.ProjectedLinear.neumannSeries T a‖ =
          ‖a + T (RadialPower.ProjectedLinear.neumannSeries T a)‖ :=
        congrArg norm (RadialPower.ProjectedLinear.neumannSeries_eq hT a)
      _ ≤ ‖a‖ + ‖T (RadialPower.ProjectedLinear.neumannSeries T a)‖ :=
        norm_add_le _ _
      _ ≤ ‖a‖ + ‖T‖ *
          ‖RadialPower.ProjectedLinear.neumannSeries T a‖ :=
        add_le_add le_rfl (T.le_opNorm _)
  have hnonneg :
      0 ≤ ‖RadialPower.ProjectedLinear.neumannSeries T a‖ :=
    norm_nonneg _
  nlinarith

noncomputable def neumannResolvent (T : X →L[ℝ] X)
    (hsmall : ‖T‖ ≤ (1 / 2 : ℝ)) : X →L[ℝ] X :=
  let hT : ‖T‖ < 1 := by linarith
  let S : X →ₗ[ℝ] X :=
    { toFun := RadialPower.ProjectedLinear.neumannSeries T
      map_add' := series_add T hT
      map_smul' := series_smul T hT }
  S.mkContinuous 2 (fun a => series_bound T hsmall a)

theorem neumannResolvent_apply (T : X →L[ℝ] X)
    (hsmall : ‖T‖ ≤ (1 / 2 : ℝ)) (a : X) :
    neumannResolvent T hsmall a =
      RadialPower.ProjectedLinear.neumannSeries T a := rfl

theorem closed_neumann_inverse (L D : X →L[ℝ] X)
    (hsmall : ‖L.comp D‖ ≤ (1 / 2 : ℝ)) :
    ∃ U : X →L[ℝ] X, ∀ f : X,
      U f = L (f + D (U f)) ∧
      ‖U f‖ ≤ 2 * ‖L f‖ ∧
      ∀ v : X, v = L (f + D v) → v = U f := by
  have hT : ‖L.comp D‖ < 1 := by linarith
  refine ⟨(neumannResolvent (L.comp D) hsmall).comp L, ?_⟩
  intro f
  change
    RadialPower.ProjectedLinear.neumannSeries (L.comp D) (L f) =
        L (f + D
          (RadialPower.ProjectedLinear.neumannSeries (L.comp D) (L f))) ∧
      ‖RadialPower.ProjectedLinear.neumannSeries (L.comp D) (L f)‖ ≤
        2 * ‖L f‖ ∧
      ∀ v : X, v = L (f + D v) →
        v = RadialPower.ProjectedLinear.neumannSeries (L.comp D) (L f)
  refine ⟨?_, series_bound (L.comp D) hsmall (L f), ?_⟩
  · simpa only [L.map_add, ContinuousLinearMap.comp_apply] using
      (RadialPower.ProjectedLinear.neumannSeries_eq hT (L f))
  · intro v hv
    apply RadialPower.ProjectedLinear.neumannSeries_unique hT
    simpa only [L.map_add, ContinuousLinearMap.comp_apply] using hv

end RadialPower.SharpInverse
