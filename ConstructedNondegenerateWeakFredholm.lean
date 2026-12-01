import ConstructedNondegenerateWeakKernel
import ConstructedNondegenerateBCFIsolation
import LinearClosedDirichletGraphBridge

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff BoundedContinuousFunction
namespace RadialPower.Nondegenerate
open ProjectionWeak ProjectedLinear NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine compact Dirichlet graph transfers a literal continuous kernel
calculation to solvability of the nonsymmetric system for all continuous data. -/
theorem positive_power_continuous_forcing_solvable {Ω:Set E} [CompactSpace (closure Ω)]
    (hb:Bornology.IsBounded Ω) (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ))
    (hGc:IsCompactOperator G) (hG:ClosedDirichletGraph G)
    (a:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hker:∀w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      w.1=G (bcfPowerCoefficient p hp a.2*w.2) →
      w.2=G (bcfPowerCoefficient q hq a.1*w.1) → w=0)
    (F H:E→ℝ) (hF:ContinuousOn F (closure Ω)) (hH:ContinuousOn H (closure Ω)) :
    ∃U V:E→ℝ,IsH01Poisson Ω
      (fun x=>p*(max (closedDatumExtension a.2 x) 0)^(p-1)*V x+F x) U ∧
      IsH01Poisson Ω
      (fun x=>q*(max (closedDatumExtension a.1 x) 0)^(q-1)*U x+H x) V := by
  let K:=bcfDirichletCompactPart p q hp hq G a
  have hK:IsCompactOperator K:=bcfDirichletCompactPart_isCompact p q hp hq G hGc a
  have hfix:∀w,K w=w → w=0:=by
    intro w hw
    exact hker w (congrArg Prod.fst hw).symm (congrArg Prod.snd hw).symm
  let f:=closedContinuousDatum hb F hF
  let h:=closedContinuousDatum hb H hH
  obtain ⟨w,hw⟩:=(compact_fixed_point_inverse K hK hfix).2 (G f,G h)
  have hu:w.1=G (bcfPowerCoefficient p hp a.2*w.2+f):=by
    have he:=congrArg Prod.fst hw
    change w.1-G (bcfPowerCoefficient p hp a.2*w.2)=G f at he
    rw [map_add]
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  have hv:w.2=G (bcfPowerCoefficient q hq a.1*w.1+h):=by
    have he:=congrArg Prod.snd hw
    change w.2-G (bcfPowerCoefficient q hq a.1*w.1)=G h at he
    rw [map_add]
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  refine ⟨closedDatumExtension w.1,closedDatumExtension w.2,?_,?_⟩
  · apply (hG (bcfPowerCoefficient p hp a.2*w.2+f) _ _ ?_
      (closedDatumExtension w.1).continuous.continuousOn).mp
    · intro x
      rw [closedDatumExtension_apply w.1 x x.property,hu]
    · intro x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx),
        BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
        bcfPowerCoefficient_apply,closedContinuousDatum_apply,f]
  · apply (hG (bcfPowerCoefficient q hq a.1*w.1+h) _ _ ?_
      (closedDatumExtension w.2).continuous.continuousOn).mp
    · intro x
      rw [closedDatumExtension_apply w.2 x x.property,hv]
    · intro x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx),
        BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
        bcfPowerCoefficient_apply,closedContinuousDatum_apply,h]

/-- No boundedness or continuity of the weak kernel is needed: compact
Fredholm solvability and actual H01 duality imply the original AE conclusion. -/
theorem positive_power_weak_kernel_zero {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ))
    (hGc:IsCompactOperator G) (hG:ClosedDirichletGraph G)
    (a:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hker:∀w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      w.1=G (bcfPowerCoefficient p hp a.2*w.2) →
      w.2=G (bcfPowerCoefficient q hq a.1*w.1) → w=0)
    {u v:E→ℝ}
    (hu:IsH01Poisson Ω
      (fun x=>p*(max (closedDatumExtension a.2 x) 0)^(p-1)*v x) u)
    (hv:IsH01Poisson Ω
      (fun x=>q*(max (closedDatumExtension a.1 x) 0)^(q-1)*u x) v) :
    u=ᵐ[volume.restrict Ω]0 ∧v=ᵐ[volume.restrict Ω]0 := by
  apply weak_coupled_kernel_zero_of_smooth_solvability hΩ ?_ hu hv
  intro F H hF _hcF hH _hcH
  exact positive_power_continuous_forcing_solvable hb p q hp hq G hGc hG a hker
    F H hF.continuous.continuousOn hH.continuous.continuousOn

end RadialPower.Nondegenerate
