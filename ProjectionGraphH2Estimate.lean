import ProjectionGraphH2
import ProjectionNormalL2Bound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RadialPower.ProjectionBoundaryRegularity

open RadialPower.ProjectionBoundaryGeometry

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A compact C2 graph admits a uniform quantitative scalar H2 estimate.
The constant depends on the graph and is chosen before the solution,
its weak-gradient witness, and the source. -/
theorem compact_graph_poisson_H2_estimate {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : E → ℝ}, DeGiorgi.MemH01 u UpperHalfPlane →
        ∀ (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane) {g : E → ℝ},
          MemLp g 2 (volume.restrict UpperHalfPlane) →
          (∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
            ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
              (∫ x in UpperHalfPlane,
                ⟪graphCoefficientField χ x (w.weakGrad x),
                  wφ.weakGrad x⟫_ℝ) =
                ∫ x in UpperHalfPlane, g x * φ x) →
          ∀ i j : Fin 2, ∃ G : E → ℝ,
            MemLp G 2 (volume.restrict UpperHalfPlane) ∧
            DeGiorgi.HasWeakPartialDeriv i G
              (fun x => w.weakGrad x j) UpperHalfPlane ∧
            eLpNorm G 2 (volume.restrict UpperHalfPlane) ≤
              ENNReal.ofReal
                (C * (l2Size UpperHalfPlane w.weakGrad +
                  l2Size UpperHalfPlane g)) := by
  have ha : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  obtain ⟨K₀, hK₀⟩ :=
    ha.continuous.bounded_above_of_compact_support hc.deriv
  obtain ⟨L₀, hL₀⟩ :=
    ha.continuous_deriv_one.bounded_above_of_compact_support
      hc.deriv.deriv
  let K : ℝ := max K₀ 0
  let L : ℝ := max L₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  have ha_bound (x : E) : |deriv χ (x 0)| ≤ K := by
    have hh : |deriv χ (x 0)| ≤ K₀ := by
      simpa only [Real.norm_eq_abs] using hK₀ (x 0)
    exact hh.trans (le_max_left _ _)
  have hb_bound (x : E) : |deriv (deriv χ) (x 0)| ≤ L := by
    have hh : |deriv (deriv χ) (x 0)| ≤ L₀ := by
      simpa only [Real.norm_eq_abs] using hL₀ (x 0)
    exact hh.trans (le_max_left _ _)
  obtain ⟨Ct, hCt, hTangential⟩ :=
    compact_graph_poisson_tangential_second hχ hc
  let C : ℝ := Ct + 1 + L + (1 + 2 * K) * Ct
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hCtC : Ct ≤ C := by
    have hextra : 0 ≤ 1 + L + (1 + 2 * K) * Ct := by
      positivity
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro u hu w g hg heq
  have hΩ : IsOpen UpperHalfPlane :=
    isOpen_lt continuous_const (by fun_prop)

  -- Reconstruct genuine vector L2 membership from the two components.
  have hw : MemLp w.weakGrad 2 (volume.restrict UpperHalfPlane) := by
    have h₀ := (w.weakGrad_component_memLp 0).continuousLinearMap_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single 0 1 : E))
    have h₁ := (w.weakGrad_component_memLp 1).continuousLinearMap_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single 1 1 : E))
    convert! h₀.add h₁ using 1
    funext x
    apply PiLp.ext
    intro k
    fin_cases k <;> simp

  let S : ℝ :=
    l2Size UpperHalfPlane w.weakGrad + l2Size UpperHalfPlane g
  have hw0 : 0 ≤ l2Size UpperHalfPlane w.weakGrad :=
    l2Size_nonneg _ _
  have hg0 : 0 ≤ l2Size UpperHalfPlane g :=
    l2Size_nonneg _ _
  have hS0 : 0 ≤ S := add_nonneg hw0 hg0
  have hCtS0 : 0 ≤ Ct * S := mul_nonneg hCt.le hS0
  have hgS : l2Size UpperHalfPlane g ≤ S := by
    dsimp [S]
    linarith

  obtain ⟨XX, hXX, hUx, hXXn⟩ :=
    hTangential hu w hg heq 0
  obtain ⟨XY, hXY, hVx, hXYn⟩ :=
    hTangential hu w hg heq 1

  have hXXr : l2Size UpperHalfPlane XX ≤ Ct * S := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hXXn
    change (eLpNorm XX 2 (volume.restrict UpperHalfPlane)).toReal ≤ Ct * S
    change (eLpNorm XX 2 (volume.restrict UpperHalfPlane)).toReal ≤
      (ENNReal.ofReal (Ct * S)).toReal at hh
    rw [ENNReal.toReal_ofReal hCtS0] at hh
    exact hh
  have hXYr : l2Size UpperHalfPlane XY ≤ Ct * S := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hXYn
    change (eLpNorm XY 2 (volume.restrict UpperHalfPlane)).toReal ≤ Ct * S
    change (eLpNorm XY 2 (volume.restrict UpperHalfPlane)).toReal ≤
      (ENNReal.ofReal (Ct * S)).toReal at hh
    rw [ENNReal.toReal_ofReal hCtS0] at hh
    exact hh

  have hVbound :
      l2Size UpperHalfPlane (fun x => w.weakGrad x 1) ≤
        l2Size UpperHalfPlane w.weakGrad := by
    have hh := l2Size_le_mul
      (w.weakGrad_component_memLp 1) hw (C := (1 : ℝ))
      (show ∀ᵐ x ∂volume.restrict UpperHalfPlane,
          ‖w.weakGrad x 1‖ ≤ 1 * ‖w.weakGrad x‖ from
        Filter.Eventually.of_forall (fun x => by
          simpa only [one_mul] using PiLp.norm_apply_le (w.weakGrad x) 1))
    simpa only [one_mul] using hh
  have hVS :
      l2Size UpperHalfPlane (fun x => w.weakGrad x 1) ≤ S := by
    dsimp [S]
    linarith

  have hUy :=
    weak_mixed_partial_commute (w.isWeakGrad 0) (w.isWeakGrad 1) hVx
  have hscalar :
      ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ UpperHalfPlane →
        (∫ x in UpperHalfPlane,
          (w.weakGrad x 0 - deriv χ (x 0) * w.weakGrad x 1) *
            (fderiv ℝ φ x) (EuclideanSpace.single 0 1) +
          (-deriv χ (x 0) * w.weakGrad x 0 +
            (1 + deriv χ (x 0)^2) * w.weakGrad x 1) *
            (fderiv ℝ φ x) (EuclideanSpace.single 1 1)) =
          ∫ x in UpperHalfPlane, g x * φ x := by
    intro φ hφ hφc hφs
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have h := heq φ (compactC1_memH01_generic hΩ hφ1 hφc hφs)
      (compactC1SobolevWitness hΩ hφ1 hφc)
    refine (integral_congr_ae ?_).trans h
    filter_upwards [] with x
    rw [coefficientPlane_inner]
    obtain ⟨h₀, h₁⟩ :=
      graphCoefficientCLM_coordinates (deriv χ (x 0)) (w.weakGrad x)
    simp only [graphCoefficientField, compactC1SobolevWitness,
      WithLp.ofLp_toLp, h₀, h₁]

  obtain ⟨hYYraw, hVy⟩ :=
    graph_normal_weak_derivative hΩ ha hc.deriv
      (w.weakGrad_component_memLp 0) (w.weakGrad_component_memLp 1)
      hXX hXY hg hUx hVx hUy hscalar
  let YY : E → ℝ :=
    normalSecondFormula
      (fun x => deriv χ (x 0))
      (fun x => deriv (deriv χ) (x 0))
      g XX (fun x => w.weakGrad x 1) XY
  have hYY : MemLp YY 2 (volume.restrict UpperHalfPlane) := by
    change MemLp
      (fun x => (-g x - XX x +
        deriv (deriv χ) (x 0) * w.weakGrad x 1 +
        2 * deriv χ (x 0) * XY x) / (1 + deriv χ (x 0)^2))
      2 (volume.restrict UpperHalfPlane)
    exact hYYraw
  have hYYderiv :
      DeGiorgi.HasWeakPartialDeriv 1 YY
        (fun x => w.weakGrad x 1) UpperHalfPlane := hVy
  obtain ⟨_, hYYsize⟩ :=
    normalSecondFormula_memLp_l2Size_le
      (ha.continuous.comp (by fun_prop))
      (ha.continuous_deriv_one.comp (by fun_prop))
      hK hL ha_bound hb_bound hg hXX
      (w.weakGrad_component_memLp 1) hXY
  change l2Size UpperHalfPlane YY ≤
    l2Size UpperHalfPlane g + l2Size UpperHalfPlane XX +
      L * l2Size UpperHalfPlane (fun x => w.weakGrad x 1) +
      2 * K * l2Size UpperHalfPlane XY at hYYsize
  have hYYr : l2Size UpperHalfPlane YY ≤ C * S := by
    have hLV := mul_le_mul_of_nonneg_left hVS hL
    have hKXY := mul_le_mul_of_nonneg_left hXYr
      (show 0 ≤ 2 * K by positivity)
    calc
      l2Size UpperHalfPlane YY ≤
          l2Size UpperHalfPlane g + l2Size UpperHalfPlane XX +
            L * l2Size UpperHalfPlane (fun x => w.weakGrad x 1) +
            2 * K * l2Size UpperHalfPlane XY := hYYsize
      _ ≤ S + Ct * S + L * S + 2 * K * (Ct * S) :=
        add_le_add (add_le_add (add_le_add hgS hXXr) hLV) hKXY
      _ ≤ C * S := by
        dsimp [C]
        nlinarith [mul_nonneg hCt.le hS0]

  have hXXbound :
      eLpNorm XX 2 (volume.restrict UpperHalfPlane) ≤
        ENNReal.ofReal (C * S) := by
    calc
      eLpNorm XX 2 (volume.restrict UpperHalfPlane) =
          ENNReal.ofReal (l2Size UpperHalfPlane XX) :=
        (ENNReal.ofReal_toReal hXX.eLpNorm_ne_top).symm
      _ ≤ ENNReal.ofReal (C * S) :=
        ENNReal.ofReal_le_ofReal
          (hXXr.trans (mul_le_mul_of_nonneg_right hCtC hS0))
  have hXYbound :
      eLpNorm XY 2 (volume.restrict UpperHalfPlane) ≤
        ENNReal.ofReal (C * S) := by
    calc
      eLpNorm XY 2 (volume.restrict UpperHalfPlane) =
          ENNReal.ofReal (l2Size UpperHalfPlane XY) :=
        (ENNReal.ofReal_toReal hXY.eLpNorm_ne_top).symm
      _ ≤ ENNReal.ofReal (C * S) :=
        ENNReal.ofReal_le_ofReal
          (hXYr.trans (mul_le_mul_of_nonneg_right hCtC hS0))
  have hYYbound :
      eLpNorm YY 2 (volume.restrict UpperHalfPlane) ≤
        ENNReal.ofReal (C * S) := by
    calc
      eLpNorm YY 2 (volume.restrict UpperHalfPlane) =
          ENNReal.ofReal (l2Size UpperHalfPlane YY) :=
        (ENNReal.ofReal_toReal hYY.eLpNorm_ne_top).symm
      _ ≤ ENNReal.ofReal (C * S) := ENNReal.ofReal_le_ofReal hYYr

  intro i j
  fin_cases j <;> fin_cases i
  · exact ⟨XX, hXX, hUx, hXXbound⟩
  · exact ⟨XY, hXY, hUy, hXYbound⟩
  · exact ⟨XY, hXY, hVx, hXYbound⟩
  · exact ⟨YY, hYY, hYYderiv, hYYbound⟩

end RadialPower.ProjectionBoundaryRegularity

#print axioms RadialPower.ProjectionBoundaryRegularity.compact_graph_poisson_H2_estimate
