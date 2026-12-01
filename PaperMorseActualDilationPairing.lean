import PaperMorseCorePointwiseMass
import PaperMorseCorePerturbation
import PaperMorseMatchedDilationLimit
import PaperMorseMatchedContinuous
import LinearMatchedDilationBounds
import PaperMorseConstantCoreCount
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.ProjectionCell
open RadialPower.LinearInverse GroundStateEnergy
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_matched_dilation_pairing_limit {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (hκ:Tendsto (fun n=>(d n).κ) atTop (𝓝 (1:ℝ)))
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)
    (i:Fin N) (w:ℕ→E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω)) (hwb:∀n,∀x∈closure Ω,|w n x|≤M)
    (b:ℝ) (v:E)
    (hw:∀R,TendstoUniformlyOn (fun n y=>w n ((d n).ξ i+(d n).cellScale i • y))
      (fun y=>b*(2+fderiv ℝ (fun x:E=>equalProfile ‖x‖) y y)+
        fderiv ℝ (fun x:E=>equalProfile ‖x‖) y v) atTop (closedBall 0 R))
    (hκone:∀n,(d n).κ=1) :
    let Su:=fun n=>matchedDilationU (d n).p (d n).κ (d n).hp (d n).hq
      ((d n).z i).2 ((d n).z i).1 ((d n).ξ i)
    let Sv:=fun n=>matchedDilationV (d n).p (d n).κ (d n).hp (d n).hq
      ((d n).z i).2 ((d n).z i).1 ((d n).ξ i)
    Tendsto (fun n=>∫x in ball ((d n).ξ i) (3*ρ),
      (d n).sharpPotentialV (z n) x*w n x*(Su n x+Sv n x))
      atTop (𝓝 (2*Real.exp (1/2:ℝ)*b*scalarDilationMass)) := by
  intro Su Sv
  let c:=Real.exp (1/2:ℝ)
  let U:E→ℝ:=fun y=>b*scalarDilation y+fderiv ℝ (fun x:E=>equalProfile ‖x‖) y v
  let test:=fun n x=>w n x*(Su n x+Sv n x)
  let limit:=fun y=>U y*(2*c*scalarDilation y)
  have hcore(n:ℕ):ball ((d n).ξ i) (3*ρ)⊆Ω:=
    (ball_subset_ball (by linarith)).trans (hinside (d n).ξ (d n).hξ i)
  have htest(n:ℕ):ContinuousOn (test n) (closure Ω):=by
    have hh:=matched_dilations_continuous (d n).p (d n).κ (d n).hp (d n).hq (d n).ξ (d n).z i
    exact (hwc n).mul (hh.1.add hh.2).continuousOn
  obtain ⟨P,C,D,_hP,hC,_hD,hbound⟩:=uniform_matched_dilation_bounds hJ hk₀ hk
    (by linarith) hH (by positivity : 0<3*ρ)
  have htestb:∀ᶠn in atTop,∀x∈ball ((d n).ξ i) (3*ρ),|test n x|≤M*C:=by
    filter_upwards [hp.eventually_ge_atTop P] with n hn x hx
    have hh:=((hbound (d n).p (d n).κ hn (d n).hκ).2.2
      (d n).hp (d n).hq ((d n).z i).2 ((d n).z i).1
      ((d n).hz i).2 ((d n).hz i).1 ((d n).ξ i)).1 x (ball_subset_closedBall hx)
    exact (abs_mul _ _).le.trans (mul_le_mul
      (hwb n x (subset_closure (hcore n hx))) ((abs_add_le _ _).trans hh)
      (abs_nonneg _) hM)
  have htestlim(y:E):Tendsto (fun n=>test n ((d n).ξ i+(d n).cellScale i • y))
      atTop (𝓝 (limit y)):=by
    have hh:=actual_scalar_matched_dilation_core_limit hH hp (fun n=>(d n).hp)
      (fun n=>((d n).hz i).2) (fun n=>((d n).hz i).1) (fun n=>(d n).ξ i) y
    have heU:(fun n=>Su n ((d n).ξ i+(d n).cellScale i • y))=
        (fun n=>matchedDilationU (d n).p 1 (d n).hp (by simpa [hκone n] using (d n).hq)
          ((d n).z i).2 ((d n).z i).1 ((d n).ξ i)
          ((d n).ξ i+Real.exp (-((d n).p*concentrationRate 1+((d n).z i).1)) • y)):=by
      funext n
      simp only [Su,ActualLinearBackground.cellScale,hκone n]
    have heV:(fun n=>Sv n ((d n).ξ i+(d n).cellScale i • y))=
        (fun n=>matchedDilationV (d n).p 1 (d n).hp (by simpa [hκone n] using (d n).hq)
          ((d n).z i).2 ((d n).z i).1 ((d n).ξ i)
          ((d n).ξ i+Real.exp (-((d n).p*concentrationRate 1+((d n).z i).1)) • y)):=by
      funext n
      simp only [Sv,ActualLinearBackground.cellScale,hκone n]
    rw [←heU] at hh
    rw [←heV] at hh
    have hwpt:=(hw (‖y‖+1)).tendsto_at (by
      simp only [mem_closedBall,dist_zero_right]; linarith)
    have ht:=hwpt.mul (hh.1.add hh.2)
    convert! ht using 1
    dsimp only [limit,U,c,scalarDilation]
    ring
  have hpj:=actual_projected_core_pointwise_mass ho hb hg hJ hk₀ hk (by linarith)
    hρ hH hCg hCr (fun ξ hξ i=>(ball_subset_ball (by linarith)).trans (hinside ξ hξ i))
    d hp hκ zero_lt_one i false test limit (mul_nonneg hM hC.le)
    (fun n=>(htest n).mono ((hcore n).trans subset_closure) |>.aestronglyMeasurable measurableSet_ball)
    htestb htestlim
  have hdiff:=actual_sharp_core_test_difference_zero ho hb hg hholder hα hα1
    hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside d hp z hz
    i false test (mul_nonneg hM hC.le) htest htestb
  have hlim:=hpj.2.2
  simp only [Bool.false_eq_true,ite_false] at hlim hdiff
  have he:(fun y:E=>translationCoefficientV 1/translationCoefficientU 1*
      Real.exp ((globalSolution (massRatioParameter globalSolution 1)).u ‖y‖)*limit y)=
      fun y=>(2*c)*(Real.exp (equalProfile ‖y‖)*U y*scalarDilation y):=by
    funext y
    rw [scalar_limit_weight_eq]
    dsimp only [limit]
    ring
  rw [he,integral_const_mul,scalar_threshold_dilation_pairing b v] at hlim
  have ht:=hlim.add hdiff
  simp only [add_sub_cancel,add_zero] at ht
  convert! ht using 1
  · funext n
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by dsimp only [test]; ring)
  · dsimp only [c]
    ring

end PlanarArxiv.Construction
