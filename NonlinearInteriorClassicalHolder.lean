import NonlinearCompactPoissonH4
import NonlinearH4ClassicalSize
import NonlinearClassicalRepresentative
import NonlinearCutoffH2Data
import NonlinearCompactClassicalH2
import ProjectionTripleCutoffGeometry
import ProjectionRigidClassicalEstimate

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

/-- A fixed genuine interior ball has a quantitative C2-Holder estimate
using only the actual value/first derivative/Laplacian size and the true W22
norm of its source. No quantitative solution Hessian is supplied. -/
theorem interior_classical_holder_of_source_w22
    {c : E} {R q : ℝ} (hR : 0<R) (hq : 2<q)
    (hball : ball c (3*R) ⊆ HP) :
    ∃ C : ℝ,0<C ∧ ∀ (u F : E → ℝ) (a D : ℝ),
      ContDiffOn ℝ 2 u (ball c (3*R)) → ContDiffOn ℝ 2 F (ball c (3*R)) →
      0≤a → (∀x∈ball c (3*R),|u x|≤a ∧ ‖fderiv ℝ u x‖≤a ∧ |Laplacian.laplacian u x|≤a) →
      HasActualW22Bound F (ball c (3*R)) D →
      (∀x∈ball c (3*R),-Laplacian.laplacian u x=F x) →
      ClassicalHalfBallC2Bound q c (R/128) u (C*(a+D)) := by
  let β : ContDiffBump c := ⟨R,2*R,hR,by linarith⟩
  have hβ : ContDiff ℝ 2 (β : E→ℝ) := β.contDiff.of_le (by norm_cast)
  have hβs : tsupport (β : E→ℝ) ⊆ ball c (3*R) := by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (show β.rOut<3*R by dsimp [β]; linarith)
  have hβone : EqOn (β : E→ℝ) (fun _=>1) (ball c R) :=
    fun x hx=>β.one_of_mem_closedBall (ball_subset_closedBall hx)
  obtain ⟨η,V,hη,hηc,hV,hVs,hηs,hs,h01,h12,hηone⟩ := fixed_three_cutoff_geometry c hR
  have hηβ (i:Fin 3) : EqOn (β:E→ℝ) (fun _=>1) (tsupport (η i)) := hβone.mono (hηs i)
  obtain ⟨CH,hCH,hHb⟩ := compact_classical_flat_H4_local_source_uniform hη hηc hβ β.hasCompactSupport hηβ
  obtain ⟨CB,hCB,hBb⟩ := fixed_cutoff_H2_data_uniform isOpen_ball hβ β.hasCompactSupport hβs
  obtain ⟨CP,hCP,hPb⟩ := compact_classical_w22_uniform
  obtain ⟨CM,hCM,hMb⟩ := compactC1_mul_uniform_w12Size_le
    ((hη 2).of_le (by norm_cast)) (hηc 2)
  have hc : 0≤c 1 := (hball (mem_ball_self (by positivity))).le
  have hr : 0<R/128 := by positivity
  obtain ⟨CE,hCE,hEb⟩ := compact_H4_classical_of_hessian_size_uniform hq (hηc 2) hc hr
  let B:=CP*CB
  let C:=CE*(CM*B+CH*(1+B))
  have hB : 0<B := mul_pos hCP hCB
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u F a D hu hF ha hub hFW hEq
  have hD : 0≤D := by obtain ⟨w,wd,h⟩:=hFW; exact (w22Size_nonneg w wd).trans h
  let P:=fun x:E=>β x*u x
  obtain ⟨hP,hPc,hP0,hP1,hP2,hPnorm⟩ := hBb u a hu ha hub
  have hPW : HasActualW22Bound P univ (B*a) := by
    apply (hPb hP hPc).mono
    have hh := mul_le_mul_of_nonneg_left hPnorm hCP.le
    simpa only [B,mul_assoc] using hh
  have hHP : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨wb,wbd,hwb⟩ := hPW.restrict hHP (subset_univ HP)
  have hwb1 : w12Size wb ≤ B*a := (w22Size_first_le wb wbd).trans hwb
  have hPs : tsupport P ⊆ ball c (3*R) := tsupport_mul_subset_left.trans hβs
  have hVR (i:Fin 3) : V i ⊆ ball c (3*R) :=
    (hVs i).trans (inter_subset_left.trans (ball_subset_ball (by linarith)))
  have hVH (i:Fin 3) : V i ⊆ HP := (hVs i).trans inter_subset_right
  have hdom (i:Fin 3) : ∀x∈tsupport (η i),x∈ball c (3*R) ↔ x∈HP := by
    intro x hx
    have hx' : x∈ball c (3*R) := ball_subset_ball (by linarith) (hηs i hx)
    exact iff_of_true hx' (hball hx')
  have hpeq (i:Fin 3) : ∀x∈tsupport (η i),-Laplacian.laplacian P x=F x := by
    intro x hx
    have hxR:=hηs i hx
    have he : P =ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hxR] with y hy
      change β y*u y=u y
      rw [hβone hy,one_mul]
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds]
    exact hEq x (ball_subset_ball (by linarith) hxR)
  obtain ⟨wv,hr1,hr2,hrb⟩ := hHb (ball c (3*R)) (ball c (3*R)) isOpen_ball isBounded_ball
    isOpen_ball hβs V hV hVR hVH hs hdom h01 h12 P F D hP hPc hPs wb hF hFW hpeq
  have hecut : graphCutoffProfile (ball c (3*R)) (fun _=>0) (η 2) P = fun x=>η 2 x*P x := by
    funext x
    simp only [graphCutoffProfile,ClassicalBridge.euclideanGraphLift_zero,preimage_id,Function.comp_id]
    by_cases hx:x∈ball c (3*R)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (fun ht=>hx (hPs ht)),mul_zero]
  have hwv : w12Size wv ≤ CM*(B*a) := by
    let wm := compactC1MultiplyWitness hHP wb ((hη 2).of_le (by norm_cast)) (hηc 2)
    rw [w12Size_congr_ae hHP wv wm (Eventually.of_forall (congrFun hecut))]
    exact (hMb HP hHP P wb wm).trans (mul_le_mul_of_nonneg_left hwb1 hCM.le)
  have hess (i:Fin 2) (wi:DeGiorgi.MemW1pWitness 2 (fun x=>wv.weakGrad x i) HP)
      (j:Fin 2) (wij:DeGiorgi.MemW1pWitness 2 (fun x=>wi.weakGrad x j) HP)
      (wijd:∀k:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wij.weakGrad x k) HP) :
      w22Size wij wijd ≤ CH*(D+B*a) :=
    (hrb i wi j wij wijd).trans (mul_le_mul_of_nonneg_left (add_le_add_right hwb1 D) hCH.le)
  have hsupport : graphCutoffProfile (ball c (3*R)) (fun _=>0) (η 2) P =ᵐ[volume.restrict HP]
      (tsupport (η 2)).indicator (graphCutoffProfile (ball c (3*R)) (fun _=>0) (η 2) P) := by
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈tsupport (η 2)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hecut]
      change η 2 x*P x=0
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  obtain ⟨v,hv,hva,hvc⟩ := hEb wv hr1 hr2 (CM*(B*a)) (CH*(D+B*a)) hwv hess hsupport
  have hclosed : closedBall c (R/128)⊆HP :=
    (closedBall_subset_ball (by linarith : R/128<3*R)).trans hball
  have hvaP : v =ᵐ[volume.restrict (ball c (R/128)∩HP)] P := by
    filter_upwards [hva,ae_restrict_mem (isOpen_ball.inter hHP).measurableSet] with x hx hxm
    rw [hx,hecut]
    change η 2 x*P x=P x
    rw [hηone (ball_subset_ball (by linarith) hxm.1),one_mul]
  have hPcBound := classicalHalfBallC2Bound_of_interior_ae hr hclosed hv hP.continuous hvaP hvc
  have hPu : EqOn P u (closedBall c (R/128)∩{x:E|0≤x 1}) := by
    intro x hx
    change β x*u x=u x
    rw [hβone (closedBall_subset_ball (by linarith : R/128<R) hx.1),one_mul]
  apply (classicalHalfBallC2Bound_congr hPcBound hPu).mono
  dsimp only [C]
  rw [mul_assoc CE]
  apply mul_le_mul_of_nonneg_left _ hCE.le
  have h1:=mul_nonneg (mul_nonneg hCM.le hB.le) hD
  have h2:=mul_nonneg (mul_nonneg hCH.le hB.le) hD
  have h3:=mul_nonneg hCH.le ha
  nlinarith

end RadialPower.Residual.Spatial
