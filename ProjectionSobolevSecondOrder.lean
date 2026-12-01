import ProjectionCoordinateMultiplierHigher

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Two genuine Sobolev orders: an actual W12 witness whose actual gradient
components themselves have W12 witnesses. This is not a candidate-jet type. -/
def MemW2 (f : E → ℝ) (Ω : Set E) : Prop :=
  ∃ w : DeGiorgi.MemW1pWitness 2 f Ω,
    ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) Ω

theorem MemW2.memW1p {Ω : Set E} {f : E → ℝ} (hf : MemW2 f Ω) :
    DeGiorgi.MemW1p 2 f Ω := hf.choose.memW1p

theorem MemW2.gradient_memW12 {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : MemW2 f Ω) (w : DeGiorgi.MemW1pWitness 2 f Ω) (i : Fin 2) :
    DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) Ω := by
  obtain ⟨v,hv⟩ := hf
  exact memW12_congr_ae (hv i) ((v.isWeakGrad i).ae_eq hΩ (w.isWeakGrad i)
    ((v.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num)))

theorem MemW2.congr_ae {Ω : Set E} {f g : E → ℝ} (hf : MemW2 f Ω)
    (hfg : f =ᵐ[volume.restrict Ω] g) : MemW2 g Ω := by
  obtain ⟨w,hw⟩ := hf
  let wg : DeGiorgi.MemW1pWitness 2 g Ω := {
    memLp := w.memLp.ae_eq hfg
    weakGrad := w.weakGrad
    weakGrad_component_memLp := w.weakGrad_component_memLp
    isWeakGrad := by
      intro i φ hφ hc hs
      refine (integral_congr_ae ?_).trans (w.isWeakGrad i φ hφ hc hs)
      filter_upwards [hfg] with x hx
      rw [hx] }
  exact ⟨wg,hw⟩

theorem MemW2.add {Ω : Set E} {f g : E → ℝ} (hf : MemW2 f Ω) (hg : MemW2 g Ω) :
    MemW2 (fun x => f x+g x) Ω := by
  obtain ⟨wf,hf⟩ := hf
  obtain ⟨wg,hg⟩ := hg
  refine ⟨wf.add wg,?_⟩
  intro i
  exact ((hf i).someWitness.add (hg i).someWitness).memW1p

theorem MemW2.smul {Ω : Set E} {f : E → ℝ} (hf : MemW2 f Ω) (c : ℝ) :
    MemW2 (fun x => c*f x) Ω := by
  obtain ⟨w,hw⟩ := hf
  refine ⟨w.smul c,?_⟩
  intro i
  exact ((hw i).someWitness.smul c).memW1p

theorem MemW2.neg {Ω : Set E} {f : E → ℝ} (hf : MemW2 f Ω) :
    MemW2 (fun x => -f x) Ω := by
  simpa only [neg_one_mul] using hf.smul (-1)

theorem MemW2.sub {Ω : Set E} {f g : E → ℝ} (hf : MemW2 f Ω) (hg : MemW2 g Ω) :
    MemW2 (fun x => f x-g x) Ω := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem MemW2.coordinateCompactC2_mul {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : MemW2 f Ω) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hc : HasCompactSupport a) (j : Fin 2) :
    MemW2 (fun x => a (x j)*f x) Ω := by
  obtain ⟨w,hw⟩ := hf
  exact ⟨coordinateCompactC1MultiplyWitness hΩ w (ha.of_le (by norm_num)) hc j,
    coordinateCompactC2MultiplyWitness_gradient_memW12 hΩ w hw ha hc j⟩

theorem MemW2.div_one_add_square {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : MemW2 f Ω) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hc : HasCompactSupport a) (j : Fin 2) :
    MemW2 (fun x => f x/(1+a (x j)^2)) Ω := by
  let b : ℝ → ℝ := fun t => (1+a t^2)⁻¹-1
  have hb : ContDiff ℝ 2 b :=
    ((contDiff_const.add (ha.pow 2)).inv (fun _ => by positivity)).sub contDiff_const
  have hbC : HasCompactSupport b := hc.comp_left (g := fun t : ℝ => (1+t^2)⁻¹-1) (by norm_num)
  convert! hf.add (hf.coordinateCompactC2_mul hΩ hb hbC j) using 1
  funext x
  dsimp [b]
  ring

end RadialPower.ProjectionBoundaryRegularity
