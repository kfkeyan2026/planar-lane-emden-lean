import SharpEquationBridge
import LinearWeakGreenTesting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open scoped ContDiff BigOperators
namespace RadialPower.SharpInverse
open ProjectedLinear ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

def finiteLift {ι:Type*} [Fintype ι] (V:ι→E→ℝ) (r:ι→ℝ) (x:E):ℝ:=∑j,r j*V j x

theorem finiteLift_contDiff {ι:Type*} [Fintype ι] {V:ι→E→ℝ}
    (hV:∀j,ContDiff ℝ 2 (V j)) (r:ι→ℝ):ContDiff ℝ 2 (finiteLift V r):=
  ContDiff.sum (fun j _=>contDiff_const.mul (hV j))

theorem finiteLift_support {ι:Type*} [Fintype ι] {V:ι→E→ℝ}
    (hc:∀j,HasCompactSupport (V j)) (r:ι→ℝ):
    HasCompactSupport (finiteLift V r) ∧ tsupport (finiteLift V r)⊆⋃j,tsupport (V j):=by
  classical
  have hk:IsCompact (⋃j,tsupport (V j)):=isCompact_iUnion hc
  have hs:tsupport (finiteLift V r)⊆⋃j,tsupport (V j):=by
    apply closure_minimal _ hk.isClosed
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    rw [image_eq_zero_of_notMem_tsupport (fun hh=>hn (mem_iUnion.mpr ⟨j,hh⟩)),mul_zero]
  exact ⟨hk.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩

theorem finiteLift_operator {ι:Type*} [Fintype ι] {V:ι→E→ℝ}
    (hV:∀j,ContDiff ℝ 2 (V j)) (r:ι→ℝ) (a:E→ℝ) (x:E):
    -Laplacian.laplacian (finiteLift V r) x-a x*finiteLift V r x=
      ∑j,r j*(-Laplacian.laplacian (V j) x-a x*V j x):=by
  have hLap:Laplacian.laplacian (finiteLift V r) x=
      ∑j,r j*Laplacian.laplacian (V j) x:=by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    unfold finiteLift
    rw [iteratedFDeriv_fun_sum_apply (fun j _=>(contDiffAt_const.mul (hV j).contDiffAt))]
    simp only [sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have he:=iteratedFDeriv_const_smul_apply' (𝕜:=ℝ) (a:=r j) (x:=x) (hV j).contDiffAt
    simp only [smul_eq_mul] at he
    rw [he]
    simp only [smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [hLap]
  simp only [finiteLift,←Finset.sum_neg_distrib,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weighted_pair_finite_sum {ι:Type*} [Fintype ι] (r:ι→ℝ) (f g:ι→ℝ)
    {C w:ℝ} (h:∀j,|f j|+|g j| ≤ C*w):
    |∑j,r j*f j|+|∑j,r j*g j| ≤ C*(∑j,|r j|)*w:=by
  have h1:=norm_sum_le (Finset.univ:Finset ι) (fun j=>r j*f j)
  have h2:=norm_sum_le (Finset.univ:Finset ι) (fun j=>r j*g j)
  simp only [Real.norm_eq_abs,abs_mul] at h1 h2
  calc
    _ ≤ (∑j,|r j| * |f j|)+(∑j,|r j| * |g j|):=add_le_add h1 h2
    _ = ∑j,|r j| * (|f j|+|g j|):=by rw [←Finset.sum_add_distrib]; congr 1; ext j; ring
    _ ≤ ∑j,|r j| * (C*w):=Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
    _ = _:=by rw [←Finset.sum_mul]; ring

theorem finiteLift_prescribed_solution {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (a b:E→ℝ) (Q:ι→E→ℝ) (hQ:∀i,Continuous (Q i)) {V:ι→E→ℝ}
    (hV:∀j,ContDiff ℝ 2 (V j)) (hc:∀j,HasCompactSupport (V j))
    (hs:∀j,tsupport (V j)⊆Ω)
    (hm:∀i j,(∫x in Ω,Q i x*(V j x+V j x))=if i=j then 1 else 0) (r:ι→ℝ):
    ContinuousPrescribedCoupledSolution Ω a b Q
      (fun x=>-Laplacian.laplacian (finiteLift V r) x-a x*finiteLift V r x)
      (fun x=>-Laplacian.laplacian (finiteLift V r) x-b x*finiteLift V r x)
      (finiteLift V r) (finiteLift V r) 0 r:=by
  classical
  have hF:=finiteLift_contDiff hV r
  obtain ⟨hFc,hFs⟩:=finiteLift_support hc r
  have hFΩ:tsupport (finiteLift V r)⊆Ω:=hFs.trans (iUnion_subset hs)
  have hp:=compact_C2_test_isH01Poisson hΩ hb hF hFc hFΩ
  refine ⟨hF.continuous.continuousOn,hF.continuous.continuousOn,?_,?_,?_⟩
  · apply isH01Poisson_source_congr hΩ hp
    intro x _
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    ring
  · apply isH01Poisson_source_congr hΩ hp
    intro x _
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    ring
  · intro i
    have he:(fun x=>Q i x*(finiteLift V r x+finiteLift V r x))=
        (fun x=>∑j,r j*(Q i x*(V j x+V j x))):=by
      funext x
      simp only [finiteLift,←Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he,integral_finsetSum]
    · simp_rw [integral_const_mul,hm]
      simp
    · intro j _
      exact (((hQ i).mul ((hV j).continuous.add (hV j).continuous)).integrable_of_hasCompactSupport
        ((hc j).add (hc j)).mul_left).integrableOn.const_mul (r j)

end RadialPower.SharpInverse
