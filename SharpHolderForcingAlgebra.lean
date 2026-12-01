import SharpH01ClosedHolder
import SharpEquationBridge
import SharpHolderCompactExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal BigOperators
namespace RadialPower.SharpSchauder
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity
open DifferentialGeometry.Analysis.Schauder
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem contDiff_holderOn_compact {S : Set E} (hS : IsCompact S)
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) {α : ℝ≥0} (hα1 : α≤1) :
    ∃ K : ℝ≥0, HolderOnWith K α v S := by
  obtain ⟨R,_,hs⟩ := hS.isBounded.subset_closedBall_lt 0 (0:E)
  obtain ⟨K,hK⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
    (isCompact_closedBall (0:E) R) (convex_closedBall (0:E) R) hv.contDiffOn hα1
  exact ⟨K,(HolderWith.restrict_iff.mp hK).mono hs⟩

theorem holder_product_on_compact {S : Set E} (hS : IsCompact S)
    {α K L : ℝ≥0} (hα : 0<α) {f g : E → ℝ}
    (hf : HolderOnWith K α f S) (hg : HolderOnWith L α g S) :
    ∃ M : ℝ≥0, HolderOnWith M α (fun x=>f x*g x) S := by
  obtain ⟨A,hA⟩ := exists_norm_bound_of_continuousOn_isCompact hS (hf.continuousOn hα)
  obtain ⟨B,hB⟩ := exists_norm_bound_of_continuousOn_isCompact hS (hg.continuousOn hα)
  refine ⟨A*L+B*K,?_⟩
  apply HolderWith.restrict_iff.mp
  convert! holderWith_smul_of_norm_le hf.holderWith hg.holderWith
    (fun x:S=>hA x x.2) (fun x:S=>hB x x.2) using 1

/-- The true total Poisson sources are Holder. The solution regularity used
here is only its existing closed C1 and H01 membership, never C2,alpha. -/
theorem prescribed_total_sources_holder {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω))
    {a b f g u v : E → ℝ} {q : ι → E → ℝ} {c r : ι → ℝ}
    (hs : ContinuousPrescribedCoupledSolution Ω a b q f g u v c r)
    (hu : ContDiffOn ℝ 1 u (closure Ω)) (hv : ContDiffOn ℝ 1 v (closure Ω))
    (hq : ∀i,ContDiff ℝ 1 (q i))
    {α Ka Kb Kf Kg : ℝ≥0} (hα : 0<α) (hα1 : α<1)
    (ha : HolderOnWith Ka α a (closure Ω)) (hbv : HolderOnWith Kb α b (closure Ω))
    (hf : HolderOnWith Kf α f (closure Ω)) (hg : HolderOnWith Kg α g (closure Ω)) :
    ∃ KF KG : ℝ≥0,
      HolderOnWith KF α (fun x=>a x*v x+(f x+∑i,c i*q i x)) (closure Ω) ∧
      HolderOnWith KG α (fun x=>b x*u x+(g x+∑i,c i*q i x)) (closure Ω) := by
  obtain ⟨Ku,hKu⟩ := h01_closedC1_holder hΩ hb hUD hs.hPu.1 hu hα hα1
  obtain ⟨Kv,hKv⟩ := h01_closedC1_holder hΩ hb hUD hs.hPv.1 hv hα hα1
  obtain ⟨Kav,hKav⟩ := holder_product_on_compact hb.isCompact_closure hα ha hKv
  obtain ⟨Kbu,hKbu⟩ := holder_product_on_compact hb.isCompact_closure hα hbv hKu
  have hQc : ContDiff ℝ 1 (fun x=>∑i,c i*q i x) :=
    ContDiff.sum (fun i _=>(contDiff_const (c:=c i)).mul (hq i))
  obtain ⟨KQ,hKQ⟩ := contDiff_holderOn_compact hb.isCompact_closure hQc hα1.le
  refine ⟨Kav+(Kf+KQ),Kbu+(Kg+KQ),?_,?_⟩
  · exact HolderWith.restrict_iff.mp
      (holderWith_add hKav.holderWith (holderWith_add hf.holderWith hKQ.holderWith))
  · exact HolderWith.restrict_iff.mp
      (holderWith_add hKbu.holderWith (holderWith_add hg.holderWith hKQ.holderWith))

end RadialPower.SharpSchauder
