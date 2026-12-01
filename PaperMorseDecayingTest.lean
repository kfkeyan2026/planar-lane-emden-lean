import PaperMorseCutoffExhaustion
import DifferentialGeometry.Analysis.Integration.Integral.Laplacian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Global integration by parts for a bounded entire solution and a decaying
test. The solution's gradient is not assumed to decay or be integrable. -/
theorem bounded_entire_decaying_test {u ψ:E→ℝ}
    (hu:ContDiff ℝ 2 u) (hψ:ContDiff ℝ 2 ψ)
    {M C:ℝ} (hM:0≤M) (hC:0≤C) (hub:∀x,|u x|≤M)
    (hval:∀x,|ψ x|≤C/(1+‖x‖))
    (hD:∀x,‖fderiv ℝ ψ x‖≤C/(1+‖x‖)^2)
    (huL:Integrable (Laplacian.laplacian u))
    (hψL:Integrable (Laplacian.laplacian ψ)) :
    (∫x,ψ x*Laplacian.laplacian u x)=∫x,Laplacian.laplacian ψ x*u x := by
  have hψb (x:E):‖ψ x‖≤C:=by
    rw [Real.norm_eq_abs]
    exact (hval x).trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg x]))
  have hleft:Integrable (fun x=>ψ x*Laplacian.laplacian u x):=
    huL.bdd_mul hψ.continuous.aestronglyMeasurable (Eventually.of_forall hψb)
  have hright:Integrable (fun x=>Laplacian.laplacian ψ x*u x):=
    hψL.mul_bdd hu.continuous.aestronglyMeasurable (Eventually.of_forall fun x=>by
      simpa only [Real.norm_eq_abs] using hub x)
  obtain ⟨K,hK,hbound⟩:=scaled_cutoff_commutator_integral_decay
    (show ContDiff ℝ 2 (unitCutoff:E→ℝ) from unitCutoff.contDiff)
    unitCutoff_inner unitCutoff_outer
  let e (n:ℕ) (x:E):=cutoffCommutator (exhaustingCutoff n) ψ x
  have hbd (n:ℕ):Integrable (fun x=>|e n x|) ∧(∫x,|e n x|)≤K*C/((n:ℝ)+1):=
    hbound ψ C (hψ.of_le (by norm_num)) hC hval hD ((n:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hec (n:ℕ):Continuous (e n):=cutoffCommutator_continuous
    (exhaustingCutoff_smooth n) (hψ.of_le (by norm_num))
  have hei (n:ℕ):Integrable (e n):=(integrable_norm_iff (hec n).aestronglyMeasurable).mp
    (by simpa only [Real.norm_eq_abs] using (hbd n).1)
  have heui (n:ℕ):Integrable (fun x=>e n x*u x):=(hei n).mul_bdd
    hu.continuous.aestronglyMeasurable (Eventually.of_forall fun x=>by
      simpa only [Real.norm_eq_abs] using hub x)
  have heub (n:ℕ):‖∫x,e n x*u x‖≤M*(K*C/((n:ℝ)+1)):=by
    calc
      _≤∫x,‖e n x*u x‖:=norm_integral_le_integral_norm _
      _≤∫x,M*|e n x|:=integral_mono (heui n).norm ((hbd n).1.const_mul M) (fun x=>by
        rw [Real.norm_eq_abs,abs_mul,mul_comm M]
        exact mul_le_mul_of_nonneg_left (hub x) (abs_nonneg _))
      _=M*(∫x,|e n x|):=integral_const_mul _ _
      _≤M*(K*C/((n:ℝ)+1)):=mul_le_mul_of_nonneg_left (hbd n).2 hM
  have het:Tendsto (fun n:ℕ=>∫x,e n x*u x) atTop (𝓝 0):=by
    apply squeeze_zero_norm heub
    have ht:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using (tendsto_const_nhds.div_atTop ht).const_mul M
  have hidentity (n:ℕ):
      (∫x,exhaustingCutoff n x*(ψ x*Laplacian.laplacian u x))=
        (∫x,exhaustingCutoff n x*(Laplacian.laplacian ψ x*u x))-(∫x,e n x*u x):=by
    have hi:=DifferentialGeometry.Analysis.integral_smul_laplacian_eq_integral_laplacian_smul
      ((exhaustingCutoff_smooth n).mul hψ) (exhaustingCutoff_compact n).mul_right
      (fun x _=>hu.contDiffAt (x:=x)) (μ:=volume)
    simp only [smul_eq_mul] at hi
    have heq (x:E):Laplacian.laplacian (fun y=>exhaustingCutoff n y*ψ y) x*u x=
        exhaustingCutoff n x*(Laplacian.laplacian ψ x*u x)-e n x*u x:=by
      have hh:=negative_laplacian_cutoff (exhaustingCutoff_smooth n) hψ x
      change -Laplacian.laplacian (fun y=>exhaustingCutoff n y*ψ y) x=
        exhaustingCutoff n x*(-Laplacian.laplacian ψ x)+e n x at hh
      nlinarith [congrArg (fun a:ℝ=>a*u x) hh]
    have hri:Integrable (fun x=>exhaustingCutoff n x*(Laplacian.laplacian ψ x*u x)):=
      hright.bdd_mul (exhaustingCutoff_smooth n).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (exhaustingCutoff_range n x).1]; exact (exhaustingCutoff_range n x).2)
    calc
      _=(∫x,(exhaustingCutoff n x*ψ x)*Laplacian.laplacian u x):=by
        apply integral_congr_ae
        exact Eventually.of_forall fun x=>by ring
      _=∫x,Laplacian.laplacian (fun y=>exhaustingCutoff n y*ψ y) x*u x:=hi
      _=_:=by simp_rw [heq]; exact integral_sub hri (heui n)
  have hl:=integral_exhaustingCutoff_tendsto hleft
  have hr: Tendsto (fun n:ℕ=>(∫x,exhaustingCutoff n x*(Laplacian.laplacian ψ x*u x))-
      (∫x,e n x*u x)) atTop (𝓝 (∫x,Laplacian.laplacian ψ x*u x)):=by
    simpa only [sub_zero] using (integral_exhaustingCutoff_tendsto hright).sub het
  exact tendsto_nhds_unique hl (hr.congr (fun n=>(hidentity n).symm))

end PlanarArxiv.MorseSphere
