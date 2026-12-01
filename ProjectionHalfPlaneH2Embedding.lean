import ProjectionCompactSobolevExponent
import ProjectionSobolevSecondOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Changing a value representative preserves the same actual weak gradient. -/
def sobolevRepresentativeWitness {p : ℝ≥0∞} {Ω : Set E} {f g : E → ℝ}
    (w : DeGiorgi.MemW1pWitness p f Ω) (hfg : f =ᵐ[volume.restrict Ω] g) :
    DeGiorgi.MemW1pWitness p g Ω := {
  memLp := w.memLp.ae_eq hfg
  weakGrad := w.weakGrad
  weakGrad_component_memLp := w.weakGrad_component_memLp
  isWeakGrad := by
    intro i φ hφ hc hs
    refine (integral_congr_ae ?_).trans (w.isWeakGrad i φ hφ hc hs)
    filter_upwards [hfg] with x hx
    rw [hx] }

theorem compact_indicator_hasCompactSupport {K : Set E} (hK : IsCompact K)
    (f : E → ℝ) : HasCompactSupport (K.indicator f) := by
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  exact hx (indicator_of_notMem hn f)

/-- A.e. support suffices: no literal compact support of an arbitrary gradient
representative is required for this Sobolev embedding. -/
theorem halfPlane_ae_compact_W12_memLp {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
    (hs : f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f) :
    MemLp f (ENNReal.ofReal (2*p/(2-p))) (volume.restrict UpperHalfPlane) := by
  let wK := sobolevRepresentativeWitness w hs
  have hmem := halfPlane_compactSupport_W12_subcritical_memLp hp hp2
    (compact_indicator_hasCompactSupport hK f) wK
  exact hmem.ae_eq hs.symm

theorem halfPlane_ae_compact_W12_eLpNorm_le {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
    (hs : f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f) :
    eLpNorm f (ENNReal.ofReal (2*p/(2-p))) (volume.restrict UpperHalfPlane) ≤
      ENNReal.ofReal (DeGiorgi.CGns 2 p) *
        (2 * ((eLpNorm (fun x => w.weakGrad x 0) 2 (volume.restrict UpperHalfPlane) +
          eLpNorm (fun x => w.weakGrad x 1) 2 (volume.restrict UpperHalfPlane)) *
          ((volume.restrict UpperHalfPlane) K) ^ (1/p-1/2 : ℝ))) := by
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  let wK := sobolevRepresentativeWitness w hs
  have hsupport : ∀ x, x ∉ K → K.indicator f x = 0 := fun x hx => indicator_of_notMem hx f
  let wP := compactSupport_lowerExponentWitness hΩ hK hp hp2 hsupport wK
  have hb := halfPlane_subcritical_eLpNorm_le hp hp2 wP (compact_indicator_hasCompactSupport hK f)
  have hn := (compactSupport_lowerExponent_eLpNorm_bounds hΩ hK hp hp2 hsupport wK).2.2
  rw [eLpNorm_congr_ae hs]
  apply hb.trans
  change _ ≤ ENNReal.ofReal (DeGiorgi.CGns 2 p) * (2 * ((_+_) * _))
  have hsum := add_le_add (hn 0) (hn 1)
  simp only [← add_mul] at hsum
  exact mul_le_mul_right (mul_le_mul_right hsum 2) _

/-- Compact support of the actual function implies a.e. support of every true
gradient; its genuine H2 witnesses yield W1q with that same gradient. -/
def halfPlane_compactH2_higherExponentWitness {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hf : ∀ x, x ∉ K → f x = 0)
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
    (hw : ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) UpperHalfPlane) :
    DeGiorgi.MemW1pWitness (ENNReal.ofReal (2*p/(2-p))) f UpperHalfPlane := by
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hfi : f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f := by
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, hf x hx]
  exact {
    memLp := halfPlane_ae_compact_W12_memLp hp hp2 hK w hfi
    weakGrad := w.weakGrad
    weakGrad_component_memLp := fun i => halfPlane_ae_compact_W12_memLp hp hp2 hK
      (hw i).someWitness (compactSupport_weakGrad_ae_indicator hΩ hK hf w i)
    isWeakGrad := w.isWeakGrad }

theorem halfPlane_compactH2_higherExponentWitness_sameGradient
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ∀ x, x ∉ K → f x = 0)
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
    (hw : ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) UpperHalfPlane) :
    (halfPlane_compactH2_higherExponentWitness hp hp2 hK hf w hw).weakGrad = w.weakGrad := rfl

/-- The upgrade also works for arbitrary a.e. representatives of compact data. -/
def halfPlane_ae_compactH2_higherExponentWitness {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hs : f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f)
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
    (hw : ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) UpperHalfPlane) :
    DeGiorgi.MemW1pWitness (ENNReal.ofReal (2*p/(2-p))) f UpperHalfPlane :=
  sobolevRepresentativeWitness
    (halfPlane_compactH2_higherExponentWitness hp hp2 hK
      (fun _x hx => indicator_of_notMem hx f) (sobolevRepresentativeWitness w hs) hw) hs.symm

theorem supercritical_exponent_choice {q : ℝ} (hq : 2 < q) :
    1 < 2*q/(2+q) ∧ 2*q/(2+q) < 2 ∧ 2*(2*q/(2+q))/(2-2*q/(2+q)) = q := by
  have hd : 0 < 2+q := by linarith
  have hlt : 2*q/(2+q) < 2 := (div_lt_iff₀ hd).mpr (by linarith)
  refine ⟨(lt_div_iff₀ hd).mpr (by linarith),hlt,?_⟩
  field_simp
  ring

/-- Every finite q>2 is achieved, with the original actual weak gradient. -/
theorem halfPlane_ae_compactH2_memW1q {q : ℝ} (hq : 2 < q)
    {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hs : f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f)
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
    (hw : ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) UpperHalfPlane) :
    ∃ wq : DeGiorgi.MemW1pWitness (ENNReal.ofReal q) f UpperHalfPlane,
      wq.weakGrad = w.weakGrad := by
  obtain ⟨hp,hp2,he⟩ := supercritical_exponent_choice hq
  let wq := halfPlane_ae_compactH2_higherExponentWitness hp hp2 hK hs w hw
  have hh : ∃ v : DeGiorgi.MemW1pWitness (ENNReal.ofReal (2*(2*q/(2+q))/(2-2*q/(2+q))))
      f UpperHalfPlane, v.weakGrad = w.weakGrad := ⟨wq,rfl⟩
  exact he ▸ hh

end RadialPower.ProjectionBoundaryRegularity
