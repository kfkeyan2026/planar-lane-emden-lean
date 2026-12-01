import LinearHigherCoverNorm
import LinearAELinearLpMap
import ProjectionSobolevSecondNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

def lowerExponentConstant {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (r : ℝ) : ℝ :=
  (μ univ ^ (1 / r - 1 / 2 : ℝ)).toReal + 1

theorem lowerExponentConstant_pos {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (r : ℝ) :
    0 < lowerExponentConstant μ r := by
  unfold lowerExponentConstant
  positivity

/-- Hölder on a finite measure space. The upper ENNReal bound is proved
finite before taking its real value, including the zero-measure case. -/
theorem eLpNorm_lower_two_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {f : Z → ℝ} {r : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (hf : MemLp f 2 μ) :
    (eLpNorm f (ENNReal.ofReal r) μ).toReal ≤
      lowerExponentConstant μ r * (eLpNorm f 2 μ).toReal := by
  have hq : ENNReal.ofReal r ≤ 2 := by exact_mod_cast ENNReal.ofReal_le_ofReal hr2
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hexp : 0 ≤ 1 / r - 1 / 2 := sub_nonneg.mpr (one_div_le_one_div_of_le hr0 hr2)
  have hn : μ univ ^ (1 / r - 1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hexp (measure_lt_top μ univ).ne).ne
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf.aestronglyMeasurable
  simp only [ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofNat] at hle
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hn) hle
  rw [ENNReal.toReal_mul] at ht
  exact ht.trans (by unfold lowerExponentConstant; nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 μ)])

/-- The actual quotient inclusion L2 -> Lr; its values represent the same function. -/
def lowerExponentLp {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] {r : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal r)] : Lp ℝ 2 μ →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ :=
  (SmoothLp.aeFunctionLinearMap μ (ENNReal.ofReal r) (fun f : Lp ℝ 2 μ => (f : Z → ℝ))
    (fun f => (Lp.memLp f).mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal hr2))
    (fun f g => Lp.coeFn_add f g) (fun c f => Lp.coeFn_smul c f)).mkContinuous
      (lowerExponentConstant μ r) (fun f => by
        rw [SmoothLp.aeFunctionLinearMap_norm, Lp.norm_def]
        exact eLpNorm_lower_two_le hr hr2 (Lp.memLp f))

theorem lowerExponentLp_coeFn {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] {r : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal r)] (f : Lp ℝ 2 μ) :
    (lowerExponentLp μ hr hr2 f : Z → ℝ) =ᵐ[μ] f :=
  SmoothLp.aeFunctionLinearMap_coeFn _ _ _ _
    (fun f g => Lp.coeFn_add f g) (fun c f => Lp.coeFn_smul c f) f

theorem weakGrad_cross_exponent_congr_ae {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (w : DeGiorgi.MemW1pWitness p u Ω) (z : DeGiorgi.MemW1pWitness q v Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) (i : Fin 2) :
    (fun x => w.weakGrad x i) =ᵐ[volume.restrict Ω] (fun x => z.weakGrad x i) := by
  have hd : DeGiorgi.HasWeakPartialDeriv i (fun x => w.weakGrad x i) v Ω := by
    intro φ hφ hc hs
    refine (integral_congr_ae ?_).trans (w.isWeakGrad i φ hφ hc hs)
    filter_upwards [huv] with x hx
    rw [hx]
  exact hd.ae_eq hΩ (z.isWeakGrad i)
    ((w.weakGrad_component_memLp i).locallyIntegrable hp)
    ((z.weakGrad_component_memLp i).locallyIntegrable hq)

/-- The bound holds for every genuine lower-exponent witness, not only
a witness chosen by lowering the exponent of the original H2 data. -/
theorem firstWeakLpSize_le_w12Size {Ω : Set E} (hΩ : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {u v : E → ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (w : DeGiorgi.MemW1pWitness (ENNReal.ofReal r) u Ω)
    (z : DeGiorgi.MemW1pWitness 2 v Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    firstWeakLpSize w ≤ lowerExponentConstant (volume.restrict Ω) r * w12Size z := by
  have hp : 1 ≤ ENNReal.ofReal r := by exact_mod_cast ENNReal.ofReal_le_ofReal hr
  have hv := eLpNorm_lower_two_le hr hr2 z.memLp
  rw [←eLpNorm_congr_ae (p := ENNReal.ofReal r) huv] at hv
  have hd (i : Fin 2) := eLpNorm_lower_two_le hr hr2 (z.weakGrad_component_memLp i)
  have he (i : Fin 2) := weakGrad_cross_exponent_congr_ae hΩ hp (by norm_num) w z huv i
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) => show
    (eLpNorm (fun x => w.weakGrad x i) (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤
      lowerExponentConstant (volume.restrict Ω) r *
        (eLpNorm (fun x => z.weakGrad x i) 2 (volume.restrict Ω)).toReal from by
    rw [eLpNorm_congr_ae (he i)]
    exact hd i)
  simpa only [firstWeakLpSize,w12Size,l2Size,mul_add,Finset.mul_sum] using add_le_add hv hs

theorem secondWeakLpSize_le_w22Size {Ω : Set E} (hΩ : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {u v : E → ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (w : DeGiorgi.MemW1pWitness (ENNReal.ofReal r) u Ω)
    (wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness (ENNReal.ofReal r) (fun x => w.weakGrad x i) Ω)
    (z : DeGiorgi.MemW1pWitness 2 v Ω)
    (zd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => z.weakGrad x i) Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) :
    secondWeakLpSize w wd ≤ lowerExponentConstant (volume.restrict Ω) r * w22Size z zd := by
  have hp : 1 ≤ ENNReal.ofReal r := by exact_mod_cast ENNReal.ofReal_le_ofReal hr
  have hv := firstWeakLpSize_le_w12Size hΩ hr hr2 w z huv
  have hd := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
    firstWeakLpSize_le_w12Size hΩ hr hr2 (wd i) (zd i)
      (weakGrad_cross_exponent_congr_ae hΩ hp (by norm_num) w z huv i))
  simpa only [secondWeakLpSize,w22Size,mul_add,Finset.mul_sum] using add_le_add hv hd

end RadialPower.ProjectedLinear
