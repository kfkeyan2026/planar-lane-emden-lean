import LinearGraphW2
import ProjectionGraphInitialNorm
import ProjectionSobolevSecondNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Norm transport for arbitrary actual W12 data, with no zero-trace premise. -/
theorem graph_w12Size_le {χ:ℝ→ℝ} (hχ:ContDiff ℝ 2 χ) (hc:HasCompactSupport χ)
    {K:ℝ} (hK:0 ≤ K) (hbound:∀t:ℝ,|deriv χ t| ≤ K)
    {Ω:Set E} (hΩ:IsOpen Ω) {u:E→ℝ} (w:DeGiorgi.MemW1pWitness 2 u Ω)
    (v:DeGiorgi.MemW1pWitness 2 (u∘euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω)) :
    w12Size v ≤ (K+3)*w12Size w := by
  let z:=graphW12Witness hΩ hχ hc w
  have hS:IsOpen (euclideanGraphLift χ ⁻¹' Ω):=
    hΩ.preimage (euclideanGraphLift_contDiff hχ).continuous
  have hm:=euclideanGraphLift_restrict_measurePreserving (hχ.of_le (by norm_num)) hΩ.measurableSet
  have hg0:MemLp (fun x=>w.weakGrad (euclideanGraphLift χ x) 0) 2
      (volume.restrict (euclideanGraphLift χ ⁻¹' Ω)):=
    (w.weakGrad_component_memLp 0).comp_measurePreserving hm
  have hg1:MemLp (fun x=>w.weakGrad (euclideanGraphLift χ x) 1) 2
      (volume.restrict (euclideanGraphLift χ ⁻¹' Ω)):=
    (w.weakGrad_component_memLp 1).comp_measurePreserving hm
  have hdχ:ContDiff ℝ 1 (deriv χ):=hχ.deriv'
  obtain ⟨hprod,hprodSize⟩:=continuous_multiplier_memLp_l2Size_le
    (hdχ.continuous.comp (by fun_prop : Continuous (fun x:E=>x 0))) hK
    (fun x:E=>hbound (x 0)) hg1
  have h0:=graph_pullback_l2Size_eq (hχ.of_le (by norm_num)) hΩ (w.weakGrad_component_memLp 0)
  have h1:=graph_pullback_l2Size_eq (hχ.of_le (by norm_num)) hΩ (w.weakGrad_component_memLp 1)
  have hu:=graph_pullback_l2Size_eq (hχ.of_le (by norm_num)) hΩ w.memLp
  have hpartial:l2Size (euclideanGraphLift χ ⁻¹' Ω) (fun x=>z.weakGrad x 0) ≤
      l2Size Ω (fun x=>w.weakGrad x 0)+K*l2Size Ω (fun x=>w.weakGrad x 1) := by
    change l2Size _ (fun x=>w.weakGrad (euclideanGraphLift χ x) 0+
      deriv χ (x 0)*w.weakGrad (euclideanGraphLift χ x) 1) ≤ _
    have hh:=l2Size_add_le hg0 hprod
    change l2Size _ (fun x=>w.weakGrad (euclideanGraphLift χ x) 0)=_ at h0
    change l2Size _ (fun x=>w.weakGrad (euclideanGraphLift χ x) 1)=_ at h1
    rw [h0] at hh
    rw [h1] at hprodSize
    exact hh.trans (add_le_add le_rfl hprodSize)
  rw [w12Size_witness_eq hS v z]
  change l2Size _ (u∘euclideanGraphLift χ)+
    ∑i:Fin 2,l2Size _ (fun x=>z.weakGrad x i) ≤ _
  simp only [Fin.sum_univ_two]
  rw [hu]
  change l2Size Ω u+(l2Size _ (fun x=>z.weakGrad x 0)+
    l2Size _ ((fun x=>w.weakGrad x 1)∘euclideanGraphLift χ)) ≤ _
  rw [h1]
  have hu0:=l2Size_nonneg Ω u
  have hg00:=l2Size_nonneg Ω (fun x=>w.weakGrad x 0)
  have hg10:=l2Size_nonneg Ω (fun x=>w.weakGrad x 1)
  simp only [w12Size,Fin.sum_univ_two]
  nlinarith [mul_nonneg hK hu0,mul_nonneg hK hg00]

/-- A constant depending only on the compact C2 graph controls both actual
weak derivative orders, for any choice of the genuine derivative witnesses. -/
theorem graph_w22Size_uniform {χ:ℝ→ℝ} (hχ:ContDiff ℝ 2 χ) (hc:HasCompactSupport χ) :
    ∃C:ℝ,0 < C ∧ ∀(Ω:Set E)(_hΩ:IsOpen Ω)(u:E→ℝ)
      (w:DeGiorgi.MemW1pWitness 2 u Ω)
      (wd:∀j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>w.weakGrad x j) Ω)
      (v:DeGiorgi.MemW1pWitness 2 (u∘euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω))
      (vd:∀j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>v.weakGrad x j) (euclideanGraphLift χ ⁻¹' Ω)),
      w22Size v vd ≤ C*w22Size w wd := by
  obtain ⟨K,hKb⟩:=graph_deriv_bounded hχ hc
  have hK:0 ≤ K:=(abs_nonneg _).trans (hKb 0)
  obtain ⟨M,hM,hMb⟩:=coordinateCompactC1MultiplyWitness_uniform_w12Size_le hχ.deriv' hc.deriv (0:Fin 2)
  let A:=K+3
  have hA:0 < A:=by dsimp [A]; linarith
  refine ⟨A*(M+2),by positivity,?_⟩
  intro Ω hΩ u w wd v vd
  have hS:IsOpen (euclideanGraphLift χ ⁻¹' Ω):=
    hΩ.preimage (euclideanGraphLift_contDiff hχ).continuous
  let z:=graphW12Witness hΩ hχ hc w
  let w0:=graphW12Witness hΩ hχ hc (wd 0)
  let w1:=graphW12Witness hΩ hχ hc (wd 1)
  let wc:=coordinateCompactC1MultiplyWitness hS w1 hχ.deriv' hc.deriv (0:Fin 2)
  have he0:(fun x=>v.weakGrad x 0) =ᵐ[volume.restrict (euclideanGraphLift χ ⁻¹' Ω)]
      (fun x=>w.weakGrad (euclideanGraphLift χ x) 0+
        deriv χ (x 0)*w.weakGrad (euclideanGraphLift χ x) 1):=
    weakGrad_component_congr_ae hS v z (Eventually.of_forall (fun _=>rfl)) 0
  have he1:(fun x=>v.weakGrad x 1) =ᵐ[volume.restrict (euclideanGraphLift χ ⁻¹' Ω)]
      (fun x=>w.weakGrad (euclideanGraphLift χ x) 1):=
    weakGrad_component_congr_ae hS v z (Eventually.of_forall (fun _=>rfl)) 1
  have hv:w12Size v ≤ A*w12Size w:=graph_w12Size_le hχ hc hK hKb hΩ w v
  have h0:w12Size w0 ≤ A*w12Size (wd 0):=graph_w12Size_le hχ hc hK hKb hΩ (wd 0) w0
  have h1:w12Size w1 ≤ A*w12Size (wd 1):=graph_w12Size_le hχ hc hK hKb hΩ (wd 1) w1
  have hd0:w12Size (vd 0) ≤ A*w12Size (wd 0)+M*A*w12Size (wd 1) := by
    rw [w12Size_congr_ae hS (vd 0) (w0.add wc) he0]
    apply (w12Size_add_le w0 wc).trans
    have hmc:=hMb _ hS _ w1
    have hm1: M*w12Size w1 ≤ M*(A*w12Size (wd 1)):=mul_le_mul_of_nonneg_left h1 hM.le
    nlinarith
  have hd1:w12Size (vd 1) ≤ A*w12Size (wd 1) := by
    rw [w12Size_congr_ae hS (vd 1) w1 he1]
    exact h1
  have hw0:=w12Size_nonneg w
  have hd00:=w12Size_nonneg (wd 0)
  have hd10:=w12Size_nonneg (wd 1)
  simp only [w22Size,Fin.sum_univ_two]
  nlinarith [mul_nonneg (mul_nonneg hA.le hM.le) hw0,
    mul_nonneg (mul_nonneg hA.le hM.le) hd00,
    mul_nonneg hA.le hw0,mul_nonneg hA.le hd00,mul_nonneg hA.le hd10]

end RadialPower.ProjectionBoundaryGeometry
