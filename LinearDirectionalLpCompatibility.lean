import LinearHilbertLpCompatibility
import LinearDirectionalHilbertAverage
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Data.Real.ConjExponents

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ×ℝ
local notation "μ" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

/-- The common slice operator remains the same after genuine rotations. -/
theorem rotatedSliceHilbertLp_compatible_two (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (θ : ℝ)
    {f : P→ℝ} (hf2 : MemLp f 2 μ) (hfp : MemLp f (2*n : ℕ) μ) :
    (rotatedSliceHilbertLp 1 (by omega) θ (hf2.toLp f):P→ℝ) =ᵐ[μ]
      (rotatedSliceHilbertLp n hn θ (hfp.toLp f):P→ℝ) := by
  have hg2 := hf2.comp_measurePreserving (planeRotation_measurePreserving θ)
  have hgp := hfp.comp_measurePreserving (planeRotation_measurePreserving θ)
  have he2 : planeRotationLp 2 θ (hf2.toLp f) = hg2.toLp (f ∘ planeRotation θ) :=
    Lp.toLp_compMeasurePreserving hf2 (planeRotation_measurePreserving θ)
  have hep : planeRotationLp (2*n : ℕ) θ (hfp.toLp f) = hgp.toLp (f ∘ planeRotation θ) :=
    Lp.toLp_compMeasurePreserving hfp (planeRotation_measurePreserving θ)
  change (planeRotationLp 2 (-θ) (sliceHilbertLp 1 (by omega)
    (planeRotationLp 2 θ (hf2.toLp f))):P→ℝ) =ᵐ[μ] _
  have hh := (planeRotation_measurePreserving (-θ)).quasiMeasurePreserving.ae_eq_comp
    (sliceHilbertLp_compatible_two n hn hg2 hgp)
  rw [he2]
  change _ =ᵐ[μ] (planeRotationLp (2*n : ℕ) (-θ)
    (sliceHilbertLp n hn (planeRotationLp (2*n : ℕ) θ (hfp.toLp f))):P→ℝ)
  rw [hep]
  exact (planeRotationLp_coeFn 2 (-θ) _).trans
    (hh.trans (planeRotationLp_coeFn (2*n : ℕ) (-θ) _).symm)

/-- Integration on a finite-measure measurable set is a genuine bounded
 linear observation on every Lp, via its actual Holder dual indicator. -/
def lpFiniteSetIntegral (p : ℝ≥0∞) [Fact (1≤p)] {s : Set P}
    (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) : Lp ℝ p μ →L[ℝ] ℝ := by
  let q := ENNReal.conjExponent p
  letI : Fact (1≤q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q).flip
    (indicatorConstLp q hs hμs (1:ℝ))

theorem lpFiniteSetIntegral_apply (p : ℝ≥0∞) [Fact (1≤p)] {s : Set P}
    (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) (f : Lp ℝ p μ) :
    lpFiniteSetIntegral p hs hμs f = ∫ x in s, f x ∂μ := by
  let : Fact (1≤ENNReal.conjExponent p) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  unfold lpFiniteSetIntegral
  rw [ContinuousLinearMap.flip_apply,ContinuousLinearMap.lpPairing_eq_integral]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p:=ENNReal.conjExponent p) (hs:=hs) (hμs:=hμs) (c:=(1:ℝ))] with x hx
  rw [ContinuousLinearMap.mul_apply',hx]
  by_cases hxs : x∈s <;> simp [hxs]

/-- Genuine angle integration preserves cross-exponent equality. The proof
 uses finite-set integral observations and actual sigma-finite uniqueness. -/
theorem directionalHilbertAverageLp_compatible_two (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (i : Fin 2)
    {f : P→ℝ} (hf2 : MemLp f 2 μ) (hfp : MemLp f (2*n : ℕ) μ) :
    (directionalHilbertAverageLp 1 (by omega) i (hf2.toLp f):P→ℝ) =ᵐ[μ]
      (directionalHilbertAverageLp n hn i (hfp.toLp f):P→ℝ) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ hs
    exact integrableOn_Lp_of_measure_ne_top _ (by norm_num) hs.ne
  · intro s _ hs
    exact integrableOn_Lp_of_measure_ne_top _ (Fact.out : (1:ℝ≥0∞)≤(2*n : ℕ)) hs.ne
  · intro s hs hμs
    rw [← lpFiniteSetIntegral_apply 2 hs hμs.ne,
      ← lpFiniteSetIntegral_apply (2*n : ℕ) hs hμs.ne]
    have he (r : ℕ) (hr : 1≤r) [Fact (1≤((2*r:ℕ):ℝ≥0∞))]
        (F : Lp ℝ (2*r:ℕ) μ) :
        lpFiniteSetIntegral (2*r:ℕ) hs hμs.ne (directionalHilbertAverageLp r hr i F) =
        (1/4:ℝ) • ∫ θ in (0:ℝ)..2*Real.pi, directionalHilbertWeight i θ •
          (∫ x in s, rotatedSliceHilbertLp r hr θ F x ∂μ) := by
      rw [directionalHilbertAverageLp,smul_apply,map_smul]
      simpa only [sliceHilbertAngularAverage,rotatedSliceHilbertLp,lpFiniteSetIntegral_apply] using
        congrArg (fun y:ℝ => (1/4:ℝ) • y)
          (rotationAverageLp_observe (2*r:ℕ) (ENNReal.natCast_ne_top _) (sliceHilbertLp r hr)
            (directionalHilbertWeight i) (directionalHilbertWeight_continuous i)
            (by norm_num : (0:ℝ)≤1) (fun θ _ => directionalHilbertWeight_abs_le i θ)
            (lpFiniteSetIntegral (2*r:ℕ) hs hμs.ne) F)
    have he1 := he 1 (by omega) (hf2.toLp f)
    apply he1.trans
    apply Eq.trans _ (he n hn (hfp.toLp f)).symm
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae (rotatedSliceHilbertLp_compatible_two n hn θ hf2 hfp))

/-- Compatibility for independently represented but AE-equal actual Lp data. -/
theorem directionalHilbertAverageLp_compatible_of_ae (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (i : Fin 2)
    (f2 : Lp ℝ 2 μ) (fp : Lp ℝ (2*n : ℕ) μ)
    (he : (f2:P→ℝ) =ᵐ[μ] (fp:P→ℝ)) :
    (directionalHilbertAverageLp 1 (by omega) i f2:P→ℝ) =ᵐ[μ]
      (directionalHilbertAverageLp n hn i fp:P→ℝ) := by
  have h2 := Lp.memLp f2
  have hp : MemLp (f2:P→ℝ) (2*n:ℕ) μ := (memLp_congr_ae he).mpr (Lp.memLp fp)
  have h := directionalHilbertAverageLp_compatible_two n hn i h2 hp
  have he2 : h2.toLp (f2:P→ℝ) = f2 := Lp.toLp_coeFn f2 h2
  have hep : hp.toLp (f2:P→ℝ) = fp := Lp.ext (hp.coeFn_toLp.trans he)
  rwa [he2,hep] at h

end RadialPower.ProjectedLinear
