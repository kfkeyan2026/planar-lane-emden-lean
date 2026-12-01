import NonlinearClosedContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual closed-space fixed-point map is jointly continuous. Only
continuity of its linear inverse, actual backgrounds and residual is used;
the nonlinear map's continuity is derived from the literal power formula. -/
theorem closed_fixed_point_map_joint_continuous {T:Type*} [TopologicalSpace T]
    {Ω:Set E} (hb:Bornology.IsBounded Ω) (p q:T → ℝ)
    (hp:∀t,1 < p t) (hq:∀t,1 < q t)
    (b c:T → closure Ω →ᵇ ℝ)
    (R:T → (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (L:T → ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
      ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)))
    (hpc:Continuous p) (hqc:Continuous q) (hbc:Continuous b) (hcc:Continuous c)
    (hR:Continuous R) (hL:Continuous L) :
    Continuous (fun w:T×((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))=>
      L w.1 (-R w.1+closedNonlinearPair hb (p w.1) (q w.1) (hp w.1) (hq w.1)
        (b w.1) (c w.1) w.2)) := by
  have hN:=closedNonlinearPair_family_continuous
    (T:=T×((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))) hb
    (fun w=>p w.1) (fun w=>q w.1) (fun w=>hp w.1) (fun w=>hq w.1)
    (fun w=>b w.1) (fun w=>c w.1) (fun w=>w.2)
    (hpc.comp continuous_fst) (hqc.comp continuous_fst)
    (hbc.comp continuous_fst) (hcc.comp continuous_fst) continuous_snd
  exact (hL.comp continuous_fst).clm_apply ((hR.comp continuous_fst).neg.add hN)

end RadialPower.NonlinearFixedPoint
