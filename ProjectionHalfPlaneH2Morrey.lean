import ProjectionHalfPlaneH2Norm
import ProjectionHalfPlaneMorrey

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem ae_compact_weakGrad {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    {f : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 f Ω)
    (hs : f =ᵐ[volume.restrict Ω] K.indicator f) (i : Fin 2) :
    (fun x => w.weakGrad x i) =ᵐ[volume.restrict Ω] K.indicator (fun x => w.weakGrad x i) :=
  compactSupport_weakGrad_ae_indicator hΩ hK (fun _x hx => indicator_of_notMem hx f)
    (sobolevRepresentativeWitness w hs) i

theorem halfPlane_ae_compactH2_norm_uniform_q {q : ℝ} (hq : 2 < q)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) UpperHalfPlane),
      f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f →
      (eLpNorm f (ENNReal.ofReal q) (volume.restrict UpperHalfPlane)).toReal+
        (eLpNorm w.weakGrad (ENNReal.ofReal q) (volume.restrict UpperHalfPlane)).toReal ≤
          C*w22Size w wd := by
  obtain ⟨hp,hp2,he⟩ := supercritical_exponent_choice hq
  have hb := halfPlane_ae_compactH2_norm_uniform hp hp2 hK
  exact he ▸ hb

/-- Actual compact H2 data have a continuous boundary representative and
uniform Holder/sup estimates in the original true W22 size. -/
theorem halfPlane_compactH2_morrey_uniform {q : ℝ} (hq : 2 < q)
    {K : Set E} (hK : IsCompact K) {c : E} {R : ℝ} (hR : 0 < R) :
    ∃ CH CS : ℝ, 0 ≤ CH ∧ 0 ≤ CS ∧ ∀ {f : E → ℝ}
      (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) UpperHalfPlane),
      f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f →
      ∃ v : E → ℝ, Continuous v ∧
        (v =ᵐ[volume.restrict (Metric.ball c (R/4) ∩ UpperHalfPlane)] f) ∧
        (∀ x ∈ Metric.ball c (R/4), ∀ y ∈ Metric.ball c (R/4),
          ‖v x-v y‖ ≤ CH*dist x y^(1-2/q)*w22Size w wd) ∧
        (∀ x ∈ Metric.ball c (R/4), ‖v x‖ ≤ CS*w22Size w wd) := by
  obtain ⟨CH,CS,hCH,hCS,hrep⟩ := halfPlane_morrey_representative_uniform hq (x₀ := c) hR
  obtain ⟨C,hC,hbound⟩ := halfPlane_ae_compactH2_norm_uniform_q hq hK
  refine ⟨CH*C,CS*C,mul_nonneg hCH hC,mul_nonneg hCS hC,?_⟩
  intro f w wd hs
  obtain ⟨wq,hgrad⟩ := halfPlane_ae_compactH2_memW1q hq hK hs w (fun i => (wd i).memW1p)
  obtain ⟨v,hv,ha,hhold,hsup⟩ := hrep wq
  have hb := hbound w wd hs
  have hg : (eLpNorm wq.weakGrad (ENNReal.ofReal q) (volume.restrict UpperHalfPlane)).toReal ≤
      C*w22Size w wd := by
    rw [hgrad]
    exact (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hb
  refine ⟨v,hv,ha,?_,?_⟩
  · intro x hx y hy
    have hm := mul_le_mul_of_nonneg_left hg
      (mul_nonneg hCH (Real.rpow_nonneg (show 0 ≤ dist x y from dist_nonneg) (1-2/q)))
    exact (hhold x hx y hy).trans (hm.trans_eq (by ring))
  · intro x hx
    have hb' := hsup x hx
    rw [hgrad] at hb'
    exact hb'.trans ((mul_le_mul_of_nonneg_left hb hCS).trans_eq (by ring))

end RadialPower.ProjectionBoundaryRegularity
