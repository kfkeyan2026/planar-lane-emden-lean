import LinearRigidW2
import ProjectionRigidNorm
import ProjectionSobolevSecondNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators ENNReal
namespace RadialPower.ProjectionBoundaryGeometry.Rigid
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Both Sobolev orders have a uniform coordinate-sum norm bound under rigid
charts. The constant is independent of the domain and of the actual solution. -/
theorem chart_w22Size_le (e:E≃ₗᵢ[ℝ]E) (a:E) {Ω:Set E} (hΩ:IsOpen Ω)
    {u:E→ℝ} (w:DeGiorgi.MemW1pWitness 2 u Ω)
    (wd:∀j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>w.weakGrad x j) Ω)
    (v:DeGiorgi.MemW1pWitness 2 (u∘chart e a) ((chart e a) ⁻¹' Ω))
    (vd:∀j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>v.weakGrad x j) ((chart e a) ⁻¹' Ω)) :
    w22Size v vd ≤ 4*w22Size w wd := by
  have hS:IsOpen ((chart e a) ⁻¹' Ω):=hΩ.preimage (chart e a).continuous
  let z:=pullbackWitness e a w
  let w0:=pullbackWitness e a (wd 0)
  let w1:=pullbackWitness e a (wd 1)
  have hcoef:∀i j:Fin 2,|e.symm (EuclideanSpace.single j 1) i| ≤ 1 := by
    intro i j
    have hh:=PiLp.norm_apply_le (e.symm (EuclideanSpace.single j 1)) i
    simpa only [Real.norm_eq_abs,e.symm.norm_map,PiLp.norm_single,abs_one] using hh
  have hd:∀i:Fin 2,w12Size (vd i) ≤ 2*(w12Size (wd 0)+w12Size (wd 1)) := by
    intro i
    let c0:=e.symm (EuclideanSpace.single 0 1) i
    let c1:=e.symm (EuclideanSpace.single 1 1) i
    let wi:=(w0.smul c0).add (w1.smul c1)
    have he:(fun x=>v.weakGrad x i) =ᵐ[volume.restrict ((chart e a) ⁻¹' Ω)]
        (fun x=>c0*w.weakGrad (chart e a x) 0+c1*w.weakGrad (chart e a x) 1) := by
      have hh:=weakGrad_component_congr_ae hS v z (Eventually.of_forall (fun _=>rfl)) i
      filter_upwards [hh] with x hx
      exact hx.trans (rotated_component_eq e (w.weakGrad (chart e a x)) i)
    rw [w12Size_congr_ae hS (vd i) wi he]
    have h0: w12Size (w0.smul c0) ≤ w12Size w0 :=
      (w12Size_smul_le w0 c0).trans (by nlinarith [hcoef i 0,w12Size_nonneg w0])
    have h1: w12Size (w1.smul c1) ≤ w12Size w1 :=
      (w12Size_smul_le w1 c1).trans (by nlinarith [hcoef i 1,w12Size_nonneg w1])
    have hb:=w12Size_add_le (w0.smul c0) (w1.smul c1)
    have hb0:=pullbackWitness_w12Size_le e a (wd 0)
    have hb1:=pullbackWitness_w12Size_le e a (wd 1)
    dsimp only [wi]
    linarith
  have hv:=chart_w12Size_le e a hΩ w v
  have h0:=hd 0
  have h1:=hd 1
  have hn:=w12Size_nonneg w
  simp only [w22Size,Fin.sum_univ_two]
  linarith

end RadialPower.ProjectionBoundaryGeometry.Rigid
