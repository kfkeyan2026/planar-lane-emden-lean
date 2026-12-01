import PaperNonlinearFiniteCutoffControl
import PaperContinuousGreenEstimates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
namespace PlanarArxiv.Construction
open RadialPower.ProjectionWeak RadialPower.ProjectionBoundaryRegularity
open SchauderBridge BoundaryGeometry.HolderGeometry
local notation "E" => PlanarPDE.Plane

/-- Original exterior value and Laplacian bounds produce a genuine Holder
extension by the constructed finite-center cutoff. The second stage upgrades
the same cutoff function whenever its actual localized source is Holder. -/
theorem finite_cutoff_poisson_estimates (D : PlanarPDE.Domain) (N:ℕ)
    {α₀ α : ℝ≥0} (hg : ∀x∈frontier D.region,C2alphaGraphBoundaryAt α₀ D.region x)
    (hα : 0<α) (hα1 : α<1) (hα₀ : α≤α₀) {r:ℝ} (hr:0<r) :
    ∃C>0,∀ξ:Fin N→E,(∀i,ball (ξ i) r⊆D.region) →
      (∀i j,i≠j→2*r≤dist (ξ i) (ξ j)) →
      ∀f u:E→ℝ,ContinuousOn f (closure D.region) →
      ContDiffOn ℝ 1 u (closure D.region) → EqOn u 0 (frontier D.region) →
      ContDiffOn ℝ 2 u D.region → (∀x∈D.region,-Laplacian.laplacian u x=f x) →
      ∀M:ℝ,0≤M →
      (∀x∈D.region,(∀i,r/16≤dist x (ξ i))→|u x|+|Laplacian.laplacian u x|≤M) →
      let η:=finiteExteriorCutoff ξ r hr
      (∃F:OriginalHolderData D α,(∀x:closure D.region,F x=η x*u x) ∧ ‖F‖≤C*M) ∧
      (∀L:ℝ,0≤L →
        (∀x∈closure D.region,∀y∈closure D.region,|η x*f x-η y*f y|≤L*dist x y^(α:ℝ)) →
        ActualC2HolderBound (α:ℝ) (closure D.region) (fun x=>η x*u x) (C*(M+L))) := by
  obtain ⟨R,d,K,hR,hR1,hd,hK,hgeom⟩:=finiteExteriorCutoff_control N hr α.coe_nonneg
    (show (α:ℝ)≤1 from hα1.le)
  obtain ⟨B,hB,hcut⟩:=cutoff_poisson_uniform_estimates D hg hα hα1 hα₀ hR hR1 hd hK.le
  refine ⟨B*(K+1),by positivity,?_⟩
  intro ξ hinside hsep f u hf hu hz hui he M hM hbound η
  obtain ⟨a,ha⟩:=hgeom D.region D.isOpen ξ hinside hsep
  have hlocal (x:E) (hx:x∈a.region) : |u x|+|Laplacian.laplacian u x|≤M := by
    rw [ha] at hx
    exact hbound x hx.1 (fun i=>(hx.2 i).le)
  have hsource (x:E) (hx:x∈D.region) : |η x*f x|≤K*M := by
    by_cases hzero:η x=0
    · rw [hzero,zero_mul,abs_zero]; positivity
    · have hfar : ∀i,r/16≤dist x (ξ i) := by
        intro i
        have hi : r/4≤dist x (ξ i) := le_of_not_gt
          (fun h=>hzero (finiteExteriorCutoff_zero hr hsep h))
        linarith
      have hfM : |f x|≤M := by
        rw [←he x hx,abs_neg]
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hbound x hx hfar)
      rw [abs_mul]
      exact mul_le_mul (a.value_bound x) hfM (abs_nonneg _) hK.le
  have hsourceClosed : ∀x∈closure D.region,|η x*f x|≤K*M :=
    continuous_closed_abs_bound D.isOpen (a.smooth.continuous.continuousOn.mul hf) (by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact hsource x hx)
  have hv (x:E) (hx:x∈a.region) : |u x|≤M :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hlocal x hx)
  have hΔ (x:E) (hx:x∈a.region) : |Laplacian.laplacian u x|≤M :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hlocal x hx)
  have hfirst:=hcut η a f u hf hu hz hui he (K*M) M (mul_nonneg hK.le hM) hM hsourceClosed hv hΔ
  constructor
  · obtain ⟨F,hF,hFn⟩:=hfirst.1
    refine ⟨F,hF,?_⟩
    have heq:B*(K*M+M)=B*(K+1)*M := by ring
    exact heq ▸ hFn
  · intro L hL hFH
    have hsourceL : ∀x∈closure D.region,|η x*f x|≤K*M+L :=
      fun x hx=>(hsourceClosed x hx).trans (le_add_of_nonneg_right hL)
    have hholderL : ∀x∈closure D.region,∀y∈closure D.region,
        |η x*f x-η y*f y|≤(K*M+L)*dist x y^(α:ℝ) := by
      intro x hx y hy
      exact (hFH x hx y hy).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg hK.le hM))
        (Real.rpow_nonneg dist_nonneg _))
    have hh:=(hcut η a f u hf hu hz hui he (K*M+L) M (by positivity) hM hsourceL hv hΔ).2 hholderL
    have hcoef : B*(K*M+L+M)≤B*(K+1)*(M+L) := by
      nlinarith only [mul_nonneg (mul_nonneg hB.le hK.le) hL]
    refine ⟨hh.1,?_,?_⟩
    · intro x hx
      exact ⟨(hh.2.1 x hx).1.trans hcoef,(hh.2.1 x hx).2.1.trans hcoef,(hh.2.1 x hx).2.2.trans hcoef⟩
    · intro x hx y hy
      have hc:=mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) (α:ℝ))
      exact ⟨(hh.2.2 x hx y hy).1.trans hc,(hh.2.2 x hx y hy).2.1.trans hc,(hh.2.2 x hx y hy).2.2.trans hc⟩

end PlanarArxiv.Construction
