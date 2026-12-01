import ProjectionSobolevSecondOrder
import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators ENNReal ContDiff Manifold
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem finite_cover_test_integral {Ω V:Set E} (hV:V⊆Ω)
    {φ:E→ℝ} (hs:tsupport φ⊆V) (f:E→ℝ) :
    (∫x in Ω,f x*φ x)=∫x in V,f x*φ x := by
  have hv:∀x,x∉V→f x*φ x=0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hs h)),mul_zero]
  have ho:∀x,x∉Ω→f x*φ x=0 := fun x hx=>hv x (fun h=>hx (hV h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hv,
    setIntegral_eq_integral_of_forall_compl_eq_zero ho]

private theorem finite_cover_test_derivative_integral {Ω V:Set E} (hV:V⊆Ω)
    {φ:E→ℝ} (hs:tsupport φ⊆V) (f:E→ℝ) (j:Fin 2) :
    (∫x in Ω,f x*(fderiv ℝ φ x) (EuclideanSpace.single j 1))=
      ∫x in V,f x*(fderiv ℝ φ x) (EuclideanSpace.single j 1) := by
  apply finite_cover_test_integral hV
  exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans hs

/-- A smooth finite partition of each compact test support proves the genuine
weak integration-by-parts identity on the original open domain. -/
theorem hasWeakPartialDeriv_finite_open_cover {ι:Type*} [Fintype ι]
    {Ω:Set E} (hΩ:IsOpen Ω) (U:ι→Set E) (hU:∀i,IsOpen (U i))
    (hcover:Ω⊆⋃i,U i) {f g:E→ℝ} {j:Fin 2}
    (hf:LocallyIntegrable f (volume.restrict Ω))
    (hg:LocallyIntegrable g (volume.restrict Ω))
    (hlocal:∀i,DeGiorgi.HasWeakPartialDeriv j g f (Ω∩U i)) :
    DeGiorgi.HasWeakPartialDeriv j g f Ω := by
  classical
  intro φ hφ hc hs
  have hcov:tsupport φ⊆⋃i,Ω∩U i := by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hcover (hs hx))
    exact mem_iUnion.mpr ⟨i,hs hx,hi⟩
  obtain ⟨ρ,hρ⟩:=SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E)
    (isClosed_tsupport φ) (fun i=>Ω∩U i) (fun i=>hΩ.inter (hU i)) hcov
  have hρsmooth:∀i,ContDiff ℝ (⊤:ℕ∞) (ρ i:E→ℝ) :=
    fun i=>contMDiff_iff_contDiff.mp (ρ i).contMDiff
  let ψ:ι→E→ℝ:=fun i x=>(ρ i:E→ℝ) x*φ x
  have hψ:∀i,ContDiff ℝ (⊤:ℕ∞) (ψ i) := fun i=>(hρsmooth i).mul hφ
  have hψsupport:∀i,tsupport (ψ i)⊆Ω∩U i := by
    intro i
    apply Subset.trans _ (hρ i)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_mul (mem_support.mp hx))
  have hψcompact:∀i,HasCompactSupport (ψ i) := by
    intro i
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    exact subset_tsupport _ (right_ne_zero_of_mul (mem_support.mp hx))
  have hsum:∀x,φ x=∑i,ψ i x := by
    intro x
    by_cases hx:x∈tsupport φ
    · have hρsum:(∑i,(ρ i:E→ℝ) x)=1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      simp only [ψ,←Finset.sum_mul,hρsum,one_mul]
    · simp only [ψ,image_eq_zero_of_notMem_tsupport hx,mul_zero,Finset.sum_const_zero]
  have hfun:φ=∑i,ψ i := by
    funext x
    simpa only [Finset.sum_apply] using hsum x
  have hderiv:∀x,(fderiv ℝ φ x) (EuclideanSpace.single j 1)=
      ∑i,(fderiv ℝ (ψ i) x) (EuclideanSpace.single j 1) := by
    intro x
    have hh:fderiv ℝ φ x=∑i,fderiv ℝ (ψ i) x := by
      calc
        _ = fderiv ℝ (∑i,ψ i) x := congrArg (fun F:E→ℝ=>fderiv ℝ F x) hfun
        _ = _ := fderiv_sum (fun i _=>(hψ i).differentiable (by simp) x)
    rw [hh,sum_apply]
  have hparts:∀i,(∫x in Ω,f x*(fderiv ℝ (ψ i) x) (EuclideanSpace.single j 1))=
      -∫x in Ω,g x*ψ i x := by
    intro i
    rw [finite_cover_test_derivative_integral inter_subset_left (hψsupport i),
      finite_cover_test_integral inter_subset_left (hψsupport i)]
    exact hlocal i (ψ i) (hψ i) (hψcompact i) (hψsupport i)
  have hiF:∀i,Integrable (fun x=>f x*(fderiv ℝ (ψ i) x) (EuclideanSpace.single j 1))
      (volume.restrict Ω) := by
    intro i
    simpa only [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport
      (((hψ i).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hψcompact i).fderiv_apply (𝕜:=ℝ) (EuclideanSpace.single j 1))
  have hiG:∀i,Integrable (fun x=>g x*ψ i x) (volume.restrict Ω) := by
    intro i
    simpa only [smul_eq_mul] using hg.integrable_smul_right_of_hasCompactSupport
      (hψ i).continuous (hψcompact i)
  calc
    _ = ∫x in Ω,∑i,f x*(fderiv ℝ (ψ i) x) (EuclideanSpace.single j 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x=>by
        change f x*(fderiv ℝ φ x) (EuclideanSpace.single j 1)=_
        rw [hderiv x,Finset.mul_sum])
    _ = ∑i,∫x in Ω,f x*(fderiv ℝ (ψ i) x) (EuclideanSpace.single j 1) :=
      integral_finsetSum _ (fun i _=>hiF i)
    _ = ∑i,-(∫x in Ω,g x*ψ i x) := Finset.sum_congr rfl (fun i _=>hparts i)
    _ = -(∑i,∫x in Ω,g x*ψ i x) := by rw [Finset.sum_neg_distrib]
    _ = -(∫x in Ω,∑i,g x*ψ i x) := by rw [integral_finsetSum _ (fun i _=>hiG i)]
    _ = -(∫x in Ω,g x*φ x) := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun x=>by
        change (∑i,g x*ψ i x)=g x*φ x
        rw [←Finset.mul_sum,←hsum x])

end RadialPower.ProjectionBoundaryRegularity
