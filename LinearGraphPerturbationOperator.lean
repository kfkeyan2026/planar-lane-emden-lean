import LinearGraphOddEquation
import LinearScalarLpMultiplier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

theorem graphOddMixedCoefficient_bound {a : ℝ → ℝ} {s : ℝ}
    (_hs : 0 ≤ s) (ha : ∀ t, |a t| ≤ s) (x : E) :
    |graphOddMixedCoefficient a x| ≤ 2*s := by
  have hsign : |Real.sign (x 1)| ≤ 1 := by
    rcases Real.sign_apply_eq (x 1) with h | h | h <;> simp [h]
  calc
    _ = 2*|Real.sign (x 1)| * |a (x 0)| := by
      simp [graphOddMixedCoefficient,abs_mul]
    _ ≤ (2*1)*s := mul_le_mul
      (mul_le_mul_of_nonneg_left hsign (by norm_num)) (ha (x 0)) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem graphOddNormalCoefficient_bound {a : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (ha : ∀ t, |a t| ≤ s) (x : E) :
    |graphOddNormalCoefficient a x| ≤ s^2 := by
  change |a (x 0)^2| ≤ s^2
  rw [abs_of_nonneg (sq_nonneg (a (x 0)))]
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg (a (x 0))) hs).mpr (ha (x 0))

theorem graphOddMixedCoefficient_memLp {a : ℝ → ℝ} (hc : Continuous a)
    {s : ℝ} (hs : 0 ≤ s) (ha : ∀ t, |a t| ≤ s) :
    MemLp (graphOddMixedCoefficient a) ∞ volume := by
  have hsign : Measurable (fun x : E => Real.sign (x 1)) := by
    unfold Real.sign
    exact measurable_const.ite (measurableSet_lt (by fun_prop) measurable_const)
      (measurable_const.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const)
  have hm : Measurable (graphOddMixedCoefficient a) :=
    (measurable_const.mul hsign).mul (hc.measurable.comp (by fun_prop))
  apply memLp_top_of_bound hm.aestronglyMeasurable (2*s)
  exact Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using graphOddMixedCoefficient_bound hs ha x)

theorem graphOddNormalCoefficient_memLp {a : ℝ → ℝ} (hc : Continuous a)
    {s : ℝ} (hs : 0 ≤ s) (ha : ∀ t, |a t| ≤ s) :
    MemLp (graphOddNormalCoefficient a) ∞ volume := by
  have hm : Measurable (graphOddNormalCoefficient a) :=
    (hc.measurable.comp (by fun_prop)).pow_const 2
  apply memLp_top_of_bound hm.aestronglyMeasurable (s^2)
  exact Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using graphOddNormalCoefficient_bound hs ha x)

theorem physicalHessianLp_compatible_of_ae (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (i j : Fin 2)
    (F : Lp ℝ 2 (volume : Measure E)) (G : Lp ℝ (2*n : ℕ) (volume : Measure E))
    (he : (F : E → ℝ) =ᵐ[volume] (G : E → ℝ)) :
    (physicalHessianLp 1 (by omega) i j F : E → ℝ) =ᵐ[volume]
      (physicalHessianLp n hn i j G : E → ℝ) := by
  have h2 := Lp.memLp F
  have hp : MemLp (F : E → ℝ) (2*n : ℕ) volume := (memLp_congr_ae he).mpr (Lp.memLp G)
  have h := physicalHessianLp_compatible_two n hn i j h2 hp
  have he2 : h2.toLp F = F := Lp.toLp_coeFn F h2
  have hep : hp.toLp F = G := Lp.ext (hp.coeFn_toLp.trans he)
  rwa [he2,hep] at h

/-- The actual scalar graph perturbation: mixed coefficient times H10,
plus the squared slope times H11, all in physical Euclidean coordinates. -/
def graphPerturbationLp (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (a : ℝ → ℝ)
    (hm : MemLp (graphOddMixedCoefficient a) ∞ volume)
    (hh : MemLp (graphOddNormalCoefficient a) ∞ volume) :
    Lp ℝ (2*n : ℕ) (volume : Measure E) →L[ℝ] Lp ℝ (2*n : ℕ) (volume : Measure E) :=
  (scalarLpMultiplier (2*n : ℕ) _ hm).comp (physicalHessianLp n hn 1 0) +
    (scalarLpMultiplier (2*n : ℕ) _ hh).comp (physicalHessianLp n hn 1 1)

theorem graphPerturbationLp_coeFn (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (a : ℝ → ℝ)
    (hm : MemLp (graphOddMixedCoefficient a) ∞ volume)
    (hh : MemLp (graphOddNormalCoefficient a) ∞ volume)
    (F : Lp ℝ (2*n : ℕ) (volume : Measure E)) :
    (graphPerturbationLp n hn a hm hh F : E → ℝ) =ᵐ[volume] fun x =>
      graphOddMixedCoefficient a x * physicalHessianLp n hn 1 0 F x +
        graphOddNormalCoefficient a x * physicalHessianLp n hn 1 1 F x := by
  apply (Lp.coeFn_add _ _).trans
  exact (scalarLpMultiplier_coeFn _ _ hm _).add (scalarLpMultiplier_coeFn _ _ hh _)

theorem graphPerturbationLp_compatible (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (a : ℝ → ℝ)
    (hm : MemLp (graphOddMixedCoefficient a) ∞ volume)
    (hh : MemLp (graphOddNormalCoefficient a) ∞ volume)
    (F : Lp ℝ 2 (volume : Measure E)) (G : Lp ℝ (2*n : ℕ) (volume : Measure E))
    (he : (F : E → ℝ) =ᵐ[volume] (G : E → ℝ)) :
    (graphPerturbationLp 1 (by omega) a hm hh F : E → ℝ) =ᵐ[volume]
      (graphPerturbationLp n hn a hm hh G : E → ℝ) := by
  filter_upwards [graphPerturbationLp_coeFn 1 (by omega) a hm hh F,
    graphPerturbationLp_coeFn n hn a hm hh G,
    physicalHessianLp_compatible_of_ae n hn 1 0 F G he,
    physicalHessianLp_compatible_of_ae n hn 1 1 F G he] with x hx hy h10 h11
  rw [hx,hy,h10,h11]

end RadialPower.ProjectedLinear
