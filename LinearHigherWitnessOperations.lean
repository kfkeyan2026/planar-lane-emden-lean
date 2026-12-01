import LinearGraphW2
import ProjectionCoordinateMultiplierHigher
import LinearSecondWeakExponentGeneral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Higher integrability of a specified genuine W1,2 witness. -/
def WitnessAtExponent {u : E → ℝ} {Ω : Set E} (p : ℝ≥0∞)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
    ∀ i : Fin 2, MemLp (fun x => w.weakGrad x i) p (volume.restrict Ω)

def witnessAtExponent {u : E → ℝ} {Ω : Set E} {p : ℝ≥0∞}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hw : WitnessAtExponent p w) :
    DeGiorgi.MemW1pWitness p u Ω :=
  ⟨hw.1,w.weakGrad,hw.2,w.isWeakGrad⟩

/-- Both actual weak derivative orders, using the original first witness. -/
def SecondWitnessAtExponent {u : E → ℝ} {Ω : Set E} (p : ℝ≥0∞)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) : Prop :=
  WitnessAtExponent p w ∧ ∀ i : Fin 2,
    ∃ wd : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω,
      WitnessAtExponent p wd

theorem secondWitnessAtExponent_memWkp {u : E → ℝ} {Ω : Set E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : SecondWitnessAtExponent p w) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 p u Ω := by
  apply DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.of_weakGrad_memWkp
    (k := 1) hp hΩ (witnessAtExponent w hw.1)
  intro i
  obtain ⟨wd,hd⟩ := hw.2 i
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p.mpr
    (witnessAtExponent wd hd).memW1p

theorem bounded_multiplier_memLp_any {μ : Measure E} {p : ℝ≥0∞}
    {c g : E → ℝ} {K : ℝ}
    (hc : AEStronglyMeasurable c μ) (hb : ∀ᵐ x ∂μ, |c x| ≤ K)
    (hg : MemLp g p μ) : MemLp (fun x => c x*g x) p μ := by
  apply MemLp.of_le_mul (c := K) hg (hc.mul hg.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  simpa only [Pi.mul_apply,norm_mul,Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))

theorem witnessAtExponent_add {Ω : Set E} {u v : E → ℝ} {p : ℝ≥0∞}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (vW : DeGiorgi.MemW1pWitness 2 v Ω)
    (hw : WitnessAtExponent p w) (hv : WitnessAtExponent p vW) :
    WitnessAtExponent p (w.add vW) := by
  refine ⟨hw.1.add hv.1,?_⟩
  intro i
  exact ((hw.2 i).add (hv.2 i)).ae_eq (Eventually.of_forall fun _ => rfl)

theorem witnessAtExponent_smul {Ω : Set E} {u : E → ℝ} {p : ℝ≥0∞}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hw : WitnessAtExponent p w) (c : ℝ) :
    WitnessAtExponent p (w.smul c) := by
  refine ⟨hw.1.const_mul c,?_⟩
  intro i
  change MemLp (fun x => c*w.weakGrad x i) p (volume.restrict Ω)
  exact (hw.2 i).const_mul c

theorem coordinateCompactC1MultiplyWitness_atExponent
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} {p : ℝ≥0∞}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hw : WitnessAtExponent p w)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (j : Fin 2) :
    WitnessAtExponent p (coordinateCompactC1MultiplyWitness hΩ w ha hc j) := by
  obtain ⟨A,hA⟩ := ha.continuous.bounded_above_of_compact_support hc
  have hAb (x : E) : |a (x j)| ≤ A := by simpa only [Real.norm_eq_abs] using hA (x j)
  have hAc : Continuous (fun x : E => a (x j)) := ha.continuous.comp (by fun_prop)
  obtain ⟨B,hB⟩ := (ha.continuous_deriv le_rfl).bounded_above_of_compact_support hc.deriv
  have hBb (x : E) : |deriv a (x j)| ≤ B := by simpa only [Real.norm_eq_abs] using hB (x j)
  have hBc : Continuous (fun x : E => deriv a (x j)) := (ha.continuous_deriv le_rfl).comp (by fun_prop)
  refine ⟨bounded_multiplier_memLp_any hAc.aestronglyMeasurable (Eventually.of_forall hAb) hw.1,?_⟩
  intro i
  simp_rw [coordinateCompactC1MultiplyWitness_gradient]
  have hfirst := bounded_multiplier_memLp_any hAc.aestronglyMeasurable
    (Eventually.of_forall hAb) (hw.2 i)
  by_cases hij : i=j
  · simpa only [if_pos hij,Pi.add_apply] using! hfirst.add
      (bounded_multiplier_memLp_any hBc.aestronglyMeasurable (Eventually.of_forall hBb) hw.1)
  · simpa only [if_neg hij,zero_mul,add_zero] using hfirst

end RadialPower.ProjectedLinear
