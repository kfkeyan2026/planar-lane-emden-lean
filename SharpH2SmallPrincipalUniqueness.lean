import LinearGlobalRoughH2Norm
import ProjectionNormalL2Bound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace RadialPower.SharpSchauder
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem bounded_measurable_mul_l2 {Ω : Set E} {a f : E → ℝ} {K : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω)) (hK : 0≤K)
    (hb : ∀ᵐ x ∂volume.restrict Ω,|a x|≤K)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun x=>a x*f x) 2 (volume.restrict Ω) ∧
      l2Size Ω (fun x=>a x*f x)≤K*l2Size Ω f := by
  have hm := ha.mul hf.aestronglyMeasurable
  have hdom : ∀ᵐ x ∂volume.restrict Ω,‖a x*f x‖≤‖K • f x‖ := by
    filter_upwards [hb] with x hx
    simp only [norm_mul,Real.norm_eq_abs,norm_smul,abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hk := hf.const_smul K
  have hmem := hk.mono hm hdom
  refine ⟨hmem,l2Size_le_mul hmem hf ?_⟩
  filter_upwards [hb] with x hx
  simpa only [Pi.mul_apply,norm_mul,Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right hx (abs_nonneg (f x))

/-- Genuine H2 uniqueness for a small measurable principal perturbation.
The threshold depends only on the domain. The original solution is assumed
only H2, and no Holder norm of its Hessian occurs in the hypotheses. -/
theorem small_principal_H2_solution_eq_zero {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x) :
    ∃ ε : ℝ,0<ε ∧ ∀ (u a b : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω)
      (wd : ∀ j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>w.weakGrad x j) Ω),
      AEStronglyMeasurable a (volume.restrict Ω) →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict Ω,|a x|≤ε ∧ |b x|≤ε) →
      ProjectionWeak.IsH01Poisson Ω
        (fun x=>a x*(wd 1).weakGrad x 0+b x*(wd 1).weakGrad x 1) u →
      u =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨C,hC,hest⟩ := finite_C4_poisson_global_H2_norm hΩ hb hgraph
  let ε := 1/(4*C)
  have hε : 0<ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro u a b w wd ha hb' hab hP
  obtain ⟨haL,haB⟩ := bounded_measurable_mul_l2 ha hε.le
    (hab.mono fun _ h=>h.1) ((wd 1).weakGrad_component_memLp 0)
  obtain ⟨hbL,hbB⟩ := bounded_measurable_mul_l2 hb' hε.le
    (hab.mono fun _ h=>h.2) ((wd 1).weakGrad_component_memLp 1)
  have hs := l2Size_add_le haL hbL
  have h0 := (w12Size_partial_le (wd 1) 0).trans (w22Size_partial_le w wd 1)
  have h1 := (w12Size_partial_le (wd 1) 1).trans (w22Size_partial_le w wd 1)
  have hrhs : l2Size Ω (fun x=>a x*(wd 1).weakGrad x 0+
      b x*(wd 1).weakGrad x 1)≤2*ε*w22Size w wd := by
    nlinarith [mul_le_mul_of_nonneg_left h0 hε.le,
      mul_le_mul_of_nonneg_left h1 hε.le]
  have hw := (hest _ _ (haL.add hbL) hP).2 w wd
  have hcε : C*(2*ε)=1/2 := by dsimp [ε]; field_simp; ring
  have hhalf : w22Size w wd≤(1/2)*w22Size w wd := by
    calc
      _≤C*l2Size Ω (fun x=>a x*(wd 1).weakGrad x 0+
          b x*(wd 1).weakGrad x 1) := hw
      _≤C*(2*ε*w22Size w wd) := mul_le_mul_of_nonneg_left hrhs hC.le
      _=(1/2)*w22Size w wd := by rw [←mul_assoc,hcε]
  have hz : l2Size Ω u=0 := by
    have hv := (w12Size_value_le w).trans (w22Size_first_le w wd)
    nlinarith [l2Size_nonneg Ω u]
  have hnorm : eLpNorm u 2 (volume.restrict Ω)=0 := by
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right w.memLp.eLpNorm_ne_top
  exact (eLpNorm_eq_zero_iff w.memLp.aestronglyMeasurable (by norm_num)).mp hnorm

end RadialPower.SharpSchauder
