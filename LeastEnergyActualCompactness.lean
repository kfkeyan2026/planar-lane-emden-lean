import LeastEnergyBoundedCompactness
import LeastEnergyCompactApproximation
import LeastEnergyExponentConsistency
import LeastEnergyYoungRange
import LeastEnergyLpTruncation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge PlanarPDE.LeastEnergy
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual full-Lr Dirichlet inverse is compact for every finite 1<r<s.
Bounded truncations are compact by genuine boundary C1 estimates; the tail
is uniformly small in a lower source exponent and is controlled by the
actual logarithmic Young estimate. No compactness or W2r estimate is assumed. -/
theorem greenLpOperator_isCompact {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {D r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal s)]
    (hD : 0 < D) (hr : 1 < r) (hrs : r < s)
    (hdiam : ∀x∈closure Ω, ∀y∈Ω, ‖x-y‖ < D) :
    IsCompactOperator (greenLpOperator hΩ hb hg (ENNReal.ofReal r) (ENNReal.ofReal s)) := by
  let t := (1+r)/2
  have ht : 1 < t := by dsimp [t]; linarith
  have htr : t < r := by dsimp [t]; linarith
  let : Fact (1 ≤ ENNReal.ofReal t) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht.le⟩
  have hbr := boundedGreenToLp_has_norm_bound hΩ hb hg hD hr hrs hdiam
  have hbt := boundedGreenToLp_has_norm_bound hΩ hb hg hD ht (htr.trans hrs) hdiam
  let T := greenLpOperator hΩ hb hg (ENNReal.ofReal r) (ENNReal.ofReal s)
  let Tt := greenLpOperator hΩ hb hg (ENNReal.ofReal t) (ENNReal.ofReal s)
  let S := boundedGreenToLp hΩ hb hg (ENNReal.ofReal s)
  apply isCompactOperator_of_uniform_bounded_approximation T S
    (boundedGreenToLp_isCompact hΩ hb hg _)
  intro ε hε
  let e := ε/(‖Tt‖+1)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨M,hM,happrox⟩ := higher_lp_uniform_bounded_approximation
    (volume.restrict Ω) ht.le htr he
  refine ⟨M,?_⟩
  intro f hf
  have hfunit : eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω) ≤ 1 := by
    rw [←Lp.enorm_def,←ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hf).trans_eq (by simp)
  obtain ⟨g,_hgm,hgb,hgtop,herr⟩ := happrox f (Lp.stronglyMeasurable f) (Lp.memLp f) hfunit
  let b := hgtop.toLp g
  have hbn : ‖b‖ ≤ M := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (show eLpNorm g ∞ (volume.restrict Ω) ≤ ENNReal.ofReal M from
        eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs] using hgb x))).trans_eq
      (ENNReal.toReal_ofReal hM.le)
  refine ⟨b,hbn,?_⟩
  have hft : MemLp f (ENNReal.ofReal t) (volume.restrict Ω) :=
    (Lp.memLp f).mono_exponent (ENNReal.ofReal_le_ofReal htr.le)
  let ft := hft.toLp f
  let bt := linftyInclusion (volume.restrict Ω) (ENNReal.ofReal t) b
  have hfeq : T f = Tt ft :=
    greenLpOperator_source_exponent_congr hΩ hb hg _ _ _
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hbr hbt f ft hft.coeFn_toLp.symm
  have hbeq : Tt bt = S b :=
    greenLpOperator_on_bounded hΩ hb hg _ _ ENNReal.ofReal_ne_top hbt b
  have htail : ((ft-bt : Lp ℝ (ENNReal.ofReal t) (volume.restrict Ω)) : E → ℝ)
      =ᵐ[volume.restrict Ω] (fun x => f x-g x) := by
    filter_upwards [Lp.coeFn_sub ft bt,hft.coeFn_toLp,
      linftyInclusion_coeFn (volume.restrict Ω) (ENNReal.ofReal t) b,
      hgtop.coeFn_toLp] with x hsub hfx hbx hbg
    change ft x = f x at hfx
    change bt x = b x at hbx
    change b x = g x at hbg
    rw [hsub,Pi.sub_apply,hfx,hbx,hbg]
  have htailn : ‖ft-bt‖ ≤ e := by
    rw [Lp.norm_def,eLpNorm_congr_ae htail]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top herr).trans_eq
      (ENNReal.toReal_ofReal he.le)
  rw [hfeq,←hbeq,←map_sub]
  calc
    ‖Tt (ft-bt)‖ ≤ ‖Tt‖*‖ft-bt‖ := Tt.le_opNorm _
    _ ≤ ‖Tt‖*e := mul_le_mul_of_nonneg_left htailn (norm_nonneg _)
    _ ≤ ε := by
      dsimp [e]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < ‖Tt‖+1)).mpr
      nlinarith

end PlanarPDE.GreenQuotient
