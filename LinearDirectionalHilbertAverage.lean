import LinearRotationAveragePairing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace RadialPower.ProjectedLinear
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def directionalHilbertWeight (i : Fin 2) (θ : ℝ) : ℝ :=
  if i = 0 then -Real.sin θ else Real.cos θ

theorem directionalHilbertWeight_continuous (i : Fin 2) :
    Continuous (directionalHilbertWeight i) := by
  unfold directionalHilbertWeight
  split_ifs
  · exact Real.continuous_sin.neg
  · exact Real.continuous_cos

theorem directionalHilbertWeight_abs_le (i : Fin 2) (θ : ℝ) :
    |directionalHilbertWeight i θ| ≤ 1 := by
  unfold directionalHilbertWeight
  split_ifs
  · simpa only [abs_neg] using Real.abs_sin_le_one θ
  · exact Real.abs_cos_le_one θ

variable (n : ℕ) (hn : 1 ≤ n) [Fact (1 ≤ ((2*n : ℕ) : ℝ≥0∞))]

/-- The quarter-normalized actual angular slice average. Identification with
a Riesz multiplier is proved separately, rather than embedded in this definition. -/
def directionalHilbertAverageLp (i : Fin 2) :
    Lp ℝ (2*n : ℕ) μ →L[ℝ] Lp ℝ (2*n : ℕ) μ :=
  (1/4 : ℝ) • sliceHilbertAngularAverage n hn (directionalHilbertWeight i)
    (directionalHilbertWeight_continuous i) (fun θ _ => directionalHilbertWeight_abs_le i θ)

theorem directionalHilbertAverageLp_apply (i : Fin 2) (f : Lp ℝ (2*n : ℕ) μ) :
    directionalHilbertAverageLp n hn i f = (1/4 : ℝ) •
      ∫ θ in (0:ℝ)..2*Real.pi, directionalHilbertWeight i θ • rotatedSliceHilbertLp n hn θ f := rfl

theorem directionalHilbertAverageLp_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 2, ‖directionalHilbertAverageLp n hn i‖ ≤ C := by
  obtain ⟨C,hC,hT⟩ := sliceHilbertAngularAverage_uniform_bound n hn
  refine ⟨C/4, by positivity, ?_⟩
  intro i
  rw [directionalHilbertAverageLp, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  calc
    _ ≤ (1/4 : ℝ)*C := mul_le_mul_of_nonneg_left (hT _ _ _) (by norm_num)
    _ = _ := by ring

theorem directionalHilbertAverageLp_pairing {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate ((2*n : ℕ) : ℝ≥0∞) q]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (i : Fin 2) (B : ℝ →L[ℝ] F →L[ℝ] G)
    (f : Lp ℝ (2*n : ℕ) μ) (g : Lp F q μ) :
    (∫ x, B ((directionalHilbertAverageLp n hn i f) x) (g x) ∂μ) =
      (1/4 : ℝ) • ∫ θ in (0:ℝ)..2*Real.pi, directionalHilbertWeight i θ •
        (∫ x, B ((rotatedSliceHilbertLp n hn θ f) x) (g x) ∂μ) := by
  let L : Lp ℝ (2*n : ℕ) μ →L[ℝ] G := (B.lpPairing μ (2*n : ℕ) q).flip g
  have he : (∫ x, B ((directionalHilbertAverageLp n hn i f) x) (g x) ∂μ) =
      L (directionalHilbertAverageLp n hn i f) := by
    simp only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  rw [he, directionalHilbertAverageLp, smul_apply, map_smul]
  congr 1
  simpa only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral,
    sliceHilbertAngularAverage, rotatedSliceHilbertLp] using
    rotationAverageLp_observe (2*n : ℕ) (ENNReal.natCast_ne_top _)
    (sliceHilbertLp n hn) (directionalHilbertWeight i) (directionalHilbertWeight_continuous i)
    (by norm_num : (0:ℝ) ≤ 1) (fun θ _ => directionalHilbertWeight_abs_le i θ) L f

end RadialPower.ProjectedLinear
