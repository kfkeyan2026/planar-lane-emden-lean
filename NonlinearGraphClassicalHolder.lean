import NonlinearGraphSourceH4
import NonlinearH4ClassicalSize
import NonlinearClassicalRepresentative
import NonlinearGraphClassicalCutoff
import ProjectionRigidClassicalEstimate
import ProjectionClassicalHalfBall

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- A continuous AE half-ball representative is the same actual function
on the whole closed half-ball, including its flat boundary. -/
theorem classicalHalfBallC2Bound_of_halfBall_ae
    {q r N:ℝ}{c:E}{v f:E→ℝ} (hc:0 ≤ c 1) (hr:0<r)
    (hv:Continuous v) (hf:Continuous f)
    (hae:v=ᵐ[volume.restrict (ball c r∩HP)] f)
    (h:ClassicalHalfBallC2Bound q c r v N) : ClassicalHalfBallC2Bound q c r f N := by
  have hHP:IsOpen HP:=isOpen_lt continuous_const (by fun_prop)
  have he:EqOn v f (ball c r∩HP):=Measure.eqOn_open_of_ae_eq hae
    (isOpen_ball.inter hHP) hv.continuousOn hf.continuousOn
  have hec:EqOn v f (closedBall c r∩{x:E|0 ≤ x 1}) := by
    have hg:closure (ball c r∩HP)=closedBall c r∩{x:E|0 ≤ x 1}:=
      (ClassicalBridge.halfBall_geometry hc hr).2.2.1
    rw [←hg]
    exact he.closure hv hf
  exact classicalHalfBallC2Bound_congr h hec

/-- A non-flat graph's true three-cutoff H4 witnesses give actual C2-Holder
bounds for the original continuous pullback on a closed half-ball. -/
theorem graph_replacement_classical_halfBall_uniform
    {τ:ℝ→ℝ} (hτ:ContDiff ℝ 4 τ) (hcτ:HasCompactSupport τ)
    {η:Fin 3→E→ℝ} (hη:∀i,ContDiff ℝ 4 (η i)) (hcη:∀i,HasCompactSupport (η i))
    {q r:ℝ}{c:E} (hq:2<q) (hc:0 ≤ c 1) (hr:0<r)
    (hηone:EqOn (η 2) (fun _=>1) (ball c r∩HP)) :
    ∃C:ℝ,0<C ∧ ∀(Ω:Set E)(D:Fin 3→Set E)
      (_hD:∀i,IsOpen (D i)) (_hDS:∀i,D i⊆euclideanGraphLift τ ⁻¹'Ω)
      (_hDH:∀i,D i⊆HP) (f P v R:E→ℝ)(A:ℝ)
      (_hs:∀i,tsupport (η i)∩HP⊆D i)
      (_h01:EqOn (η 0) (fun _=>1) (D 1))
      (_h12:EqOn (η 1) (fun _=>1) (D 2))
      (wb:DeGiorgi.MemW1pWitness 2 v HP),
      Continuous P→HasActualW22Bound R HP A→EqOn v (P∘euclideanGraphLift τ) (D 0)→
      (∀i,∀x∈tsupport (η i)∩HP,f (euclideanGraphLift τ x)=R x)→
      (∀i,LocalizedGraphPoisson Ω HP τ (η i) f P)→
      ClassicalHalfBallC2Bound q c r (P∘euclideanGraphLift τ) (C*(A+w12Size wb)) := by
  obtain ⟨CH,hCH,hH4⟩:=graph_localized_replacement_w22_H4_uniform hτ hcτ hη hcη
  obtain ⟨CM,hCM,hMul⟩:=compactC1_mul_uniform_w12Size_le ((hη 2).of_le (by norm_num)) (hcη 2)
  obtain ⟨CE,hCE,hClass⟩:=compact_H4_classical_of_hessian_size_uniform hq (hcη 2).isCompact hc hr
  let C:=CE*(CM+CH+1)
  have hC:0<C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Ω D hD hDS hDH f P v R A hs h01 h12 wb hPcont hRW he hRep hLP
  have hHP:IsOpen HP:=isOpen_lt continuous_const (by fun_prop)
  have hA:0 ≤ A:=by obtain ⟨w,wd,hw⟩:=hRW; exact (w22Size_nonneg w wd).trans hw
  obtain ⟨wv,hr1,hr2,hess⟩:=hH4 Ω D hD hDS hDH f P v R A hs h01 h12 wb hRW he hRep hLP
  have hinside (x:E)(hx:x∈tsupport (η 2)∩HP):x∈D 0 := by
    have hx2:=hs 2 hx
    have hx1: x∈D 1:=hs 1 ⟨subset_closure (by
      show η 1 x≠0
      rw [h12 hx2]
      norm_num),hx.2⟩
    exact hs 0 ⟨subset_closure (by
      show η 0 x≠0
      rw [h01 hx1]
      norm_num),hx.2⟩
  have hecut:graphCutoffProfile Ω τ (η 2) P =ᵐ[volume.restrict HP] (fun x=>η 2 x*v x) := by
    filter_upwards [ae_restrict_mem hHP.measurableSet] with x hx
    by_cases hxη:x∈tsupport (η 2)
    · have hxΩ:=hDS 2 (hs 2 ⟨hxη,hx⟩)
      simp only [graphCutoffProfile,indicator_of_mem hxΩ]
      rw [he (hinside x ⟨hxη,hx⟩)]
    · simp only [graphCutoffProfile,image_eq_zero_of_notMem_tsupport hxη,zero_mul]
  let wm:=compactC1MultiplyWitness hHP wb ((hη 2).of_le (by norm_num)) (hcη 2)
  have hwv:w12Size wv ≤ CM*w12Size wb:=by
    rw [w12Size_congr_ae hHP wv wm hecut]
    exact hMul HP hHP v wb wm
  obtain ⟨g,hgc,hga,hgb⟩:=hClass wv hr1 hr2 (CM*w12Size wb) (CH*(A+w12Size wb)) hwv hess
    graphCutoffProfile_ae_indicator
  have hgaP:g=ᵐ[volume.restrict (ball c r∩HP)] (P∘euclideanGraphLift τ):=by
    filter_upwards [hga,ae_restrict_mem (isOpen_ball.inter hHP).measurableSet] with x hx hxm
    rw [hx]
    have hxη:x∈tsupport (η 2):=subset_closure (by
      show η 2 x≠0
      rw [hηone hxm]
      norm_num)
    have hxΩ:=hDS 2 (hs 2 ⟨hxη,hxm.2⟩)
    simp only [graphCutoffProfile,indicator_of_mem hxΩ,hηone hxm,one_mul]
  have hPc:=hPcont.comp (euclideanGraphLift_contDiff hτ).continuous
  have hsame:=classicalHalfBallC2Bound_of_halfBall_ae hc hr hgc hPc hgaP hgb
  apply hsame.mono
  have hw:=w12Size_nonneg wb
  calc
    _ ≤ CE*((CM+CH+1)*(A+w12Size wb)):=by
      apply mul_le_mul_of_nonneg_left _ hCE.le
      nlinarith
    _ = _:=by dsimp [C]; ring

end RadialPower.Residual.Spatial
