import ReducedActualExteriorHessianContinuity
import ReducedExteriorProductNeighborhood
import ReducedBCFJointC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ReducedC1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- Genuine exterior Hessians are jointly continuous, including parameter
dependence, from the actual uniform spatial Holder estimate. -/
theorem exterior_hessian_continuousOn
    {N : ℕ} {U : Set X} {Ω : Set Plane} (hU : IsOpen U) (hΩ : IsOpen Ω)
    {r₀ α A : ℝ} (hA : 0 ≤ A) (hα : 0 < α)
    (ξ : X → Fin N → Plane) (hξ : ContinuousOn ξ U)
    (u v : X → Plane → ℝ)
    (GU GV : X → closure Ω →ᵇ (Plane →L[ℝ] ℝ))
    (hGU : ContinuousOn GU U) (hGV : ContinuousOn GV U)
    (heU : ∀ t∈U, ∀ x:Plane, ∀ hx:x∈Ω, GU t ⟨x,subset_closure hx⟩=fderiv ℝ (u t) x)
    (heV : ∀ t∈U, ∀ x:Plane, ∀ hx:x∈Ω, GV t ⟨x,subset_closure hx⟩=fderiv ℝ (v t) x)
    (hjets : ∀ t∈U, NonlinearFixedPoint.ActualExteriorC2Bound Ω (ξ t) r₀ α (u t) (v t) A) :
    let R : Set (X×Plane) := {z | z.1∈U ∧ z.2∈Ω ∧ ∀ i,r₀<‖z.2-ξ z.1 i‖}
    ContinuousOn (fun z:X×Plane => fderiv ℝ (fderiv ℝ (u z.1)) z.2) R ∧
    ContinuousOn (fun z:X×Plane => fderiv ℝ (fderiv ℝ (v z.1)) z.2) R := by
  dsimp only
  have hh (z : X×Plane) (hz : z.1∈U ∧ z.2∈Ω ∧ ∀ i,r₀<‖z.2-ξ z.1 i‖) :
      ContinuousAt (fun q:X×Plane => fderiv ℝ (fderiv ℝ (u q.1)) q.2) z ∧
      ContinuousAt (fun q:X×Plane => fderiv ℝ (fderiv ℝ (v q.1)) q.2) z := by
    obtain ⟨r,hr,S,hS,hball,hfar⟩ := exterior_product_neighborhood hΩ ξ
      ((hξ z.1 hz.1).continuousAt (hU.mem_nhds hz.1)) hz.2.1 hz.2.2
    exact actual_exterior_hessian_joint_continuousAt
      (inter_mem hS (hU.mem_nhds hz.1)) hr hA hα ξ u v GU GV
      (hGU.mono inter_subset_right) (hGV.mono inter_subset_right)
      (fun t ht => heU t ht.2) (fun t ht => heV t ht.2)
      (fun t ht => hjets t ht.2) hball
      (fun t ht x hx i => (hfar t ht.1 x hx i).le)
  exact ⟨fun z hz => (hh z hz).1.continuousWithinAt,
    fun z hz => (hh z hz).2.continuousWithinAt⟩

/-- The actual closed-gradient C1 family and the uniform spatial C2-Holder
bound imply joint C1 of the literal ordinary gradients away from the cores.
No mixed derivative or Hessian parameter regularity is assumed. -/
theorem exterior_gradients_joint_contDiffAt
    {N : ℕ} {U : Set X} {Ω : Set Plane} (hU : IsOpen U) (hΩ : IsOpen Ω)
    {r₀ α A : ℝ} (hA : 0 ≤ A) (hα : 0 < α)
    (ξ : X → Fin N → Plane) (hξ : ContinuousOn ξ U)
    (u v : X → Plane → ℝ)
    (GU GV : X → closure Ω →ᵇ (Plane →L[ℝ] ℝ))
    (hGU : ContDiffOn ℝ 1 GU U) (hGV : ContDiffOn ℝ 1 GV U)
    (heU : ∀ t∈U, ∀ x:Plane, ∀ hx:x∈Ω, GU t ⟨x,subset_closure hx⟩=fderiv ℝ (u t) x)
    (heV : ∀ t∈U, ∀ x:Plane, ∀ hx:x∈Ω, GV t ⟨x,subset_closure hx⟩=fderiv ℝ (v t) x)
    (hjets : ∀ t∈U, NonlinearFixedPoint.ActualExteriorC2Bound Ω (ξ t) r₀ α (u t) (v t) A) :
    ∀ z:X×Plane, z.1∈U → z.2∈Ω → (∀ i,r₀<‖z.2-ξ z.1 i‖) →
      ContDiffAt ℝ 1 (fun q:X×Plane => fderiv ℝ (u q.1) q.2) z ∧
      ContDiffAt ℝ 1 (fun q:X×Plane => fderiv ℝ (v q.1) q.2) z := by
  obtain ⟨hHU,hHV⟩ := exterior_hessian_continuousOn hU hΩ hA hα ξ hξ
    u v GU GV hGU.continuousOn hGV.continuousOn heU heV hjets
  intro z hz hx hfarz
  obtain ⟨r,hr,S,hS,hball,hfar⟩ := exterior_product_neighborhood hΩ ξ
    ((hξ z.1 hz).continuousAt (hU.mem_nhds hz)) hx hfarz
  obtain ⟨V,hVS,hV,hzV⟩ := _root_.mem_nhds_iff.mp (inter_mem hS (hU.mem_nhds hz))
  have hVU : V⊆U := fun t ht => (hVS ht).2
  have hprod : V×ˢball z.2 (2*r) ⊆
      {q:X×Plane | q.1∈U ∧ q.2∈Ω ∧ ∀ i,r₀<‖q.2-ξ q.1 i‖} := by
    intro q hq
    exact ⟨hVU hq.1,hball hq.2,hfar q.1 (hVS hq.1).1 q.2 hq.2⟩
  have hlocal (w : X → Plane → ℝ) (G : X → closure Ω →ᵇ (Plane →L[ℝ] ℝ))
      (hG : ContDiffOn ℝ 1 G U)
      (he : ∀ t∈U, ∀ x:Plane, ∀ hx:x∈Ω, G t ⟨x,subset_closure hx⟩=fderiv ℝ (w t) x)
      (hH : ContinuousOn (fun q:X×Plane => fderiv ℝ (fderiv ℝ (w q.1)) q.2)
        {q | q.1∈U ∧ q.2∈Ω ∧ ∀ i,r₀<‖q.2-ξ q.1 i‖})
      (hC2 : ∀ t∈U, ∀ x∈Ω, (∀ i,r₀≤‖x-ξ t i‖) → ContDiffAt ℝ 2 (w t) x) :
      ContDiffAt ℝ 1 (fun q:X×Plane => fderiv ℝ (w q.1) q.2) z := by
    have hc := bcf_family_joint_contDiffOn_one hV isOpen_ball
      (hball.trans subset_closure) G (hG.mono hVU)
      (fun q:X×Plane => fderiv ℝ (w q.1) q.2)
      (fun t ht x hx' => (he t (hVU ht) x (hball hx')).symm)
      (fun q:X×Plane => fderiv ℝ (fderiv ℝ (w q.1)) q.2)
      (hH.mono hprod) (by
        intro q hq
        exact (((hC2 q.1 (hVU hq.1) q.2 (hball hq.2)
          (fun i => (hfar q.1 (hVS hq.1).1 q.2 hq.2 i).le)).fderiv_right
            (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt)
    exact hc.contDiffAt ((hV.prod isOpen_ball).mem_nhds
      ⟨hzV,mem_ball_self (by positivity : 0<2*r)⟩)
  exact ⟨hlocal u GU hGU heU hHU (fun t ht x hx' hf => ((hjets t ht).hinterior x hx' hf).1),
    hlocal v GV hGV heV hHV (fun t ht x hx' hf => ((hjets t ht).hinterior x hx' hf).2)⟩

end RadialPower.ReducedC1
