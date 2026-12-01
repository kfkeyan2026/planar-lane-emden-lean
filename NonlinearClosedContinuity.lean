import NonlinearClosedEstimates
import LinearActualWeightContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Joint real-power continuity includes zero bases because both exponents
p and p-1 are strictly positive. No positivity of the shifted base is used. -/
theorem physicalNonlinearRemainder_family_continuous {T:Type*} [TopologicalSpace T]
    {p b h:T → ℝ} (hp:∀t,1 < p t) (hpc:Continuous p)
    (hbc:Continuous b) (hhc:Continuous h) :
    Continuous (fun t=>physicalNonlinearRemainder (p t) (b t) (h t)) := by
  have hbase:Continuous (fun t=>max (b t) 0):=hbc.max continuous_const
  have hshift:Continuous (fun t=>max (b t+h t) 0):=(hbc.add hhc).max continuous_const
  exact (hshift.rpow hpc (fun t=>Or.inr (zero_lt_one.trans (hp t)))).sub
    (hbase.rpow hpc (fun t=>Or.inr (zero_lt_one.trans (hp t)))) |>.sub
      ((hpc.mul (hbase.rpow (hpc.sub continuous_const)
        (fun t=>Or.inr (sub_pos.mpr (hp t))))).mul hhc)

/-- The literal closed nonlinear remainder varies in the BCF norm. Its
extension is evaluated only on the original closure, where it is exact. -/
theorem closedNonlinearRemainder_family_continuous {T:Type*} [TopologicalSpace T]
    {Ω:Set E} (hb:Bornology.IsBounded Ω) (p:T → ℝ) (hp:∀t,1 < p t)
    (b h:T → closure Ω →ᵇ ℝ) (hpc:Continuous p) (hbc:Continuous b) (hhc:Continuous h) :
    Continuous (fun t=>closedNonlinearRemainder hb (p t) (hp t) (b t) (h t)) := by
  let : CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  apply closed_family_continuous
  simp only [closedNonlinearRemainder_apply]
  exact physicalNonlinearRemainder_family_continuous (fun t=>hp t.1)
    (hpc.comp continuous_fst) ((hbc.comp continuous_fst).eval continuous_snd)
    ((hhc.comp continuous_fst).eval continuous_snd)

/-- Actual coupled nonlinear source order is preserved: (Np psi,Nq phi).
Both exponents, backgrounds and correction components may vary. -/
theorem closedNonlinearPair_family_continuous {T:Type*} [TopologicalSpace T]
    {Ω:Set E} (hb:Bornology.IsBounded Ω) (p q:T → ℝ)
    (hp:∀t,1 < p t) (hq:∀t,1 < q t)
    (b c:T → closure Ω →ᵇ ℝ)
    (z:T → (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hpc:Continuous p) (hqc:Continuous q)
    (hbc:Continuous b) (hcc:Continuous c) (hzc:Continuous z) :
    Continuous (fun t=>closedNonlinearPair hb (p t) (q t) (hp t) (hq t) (b t) (c t) (z t)) :=
  (closedNonlinearRemainder_family_continuous hb p hp b (fun t=>(z t).2) hpc hbc hzc.snd).prodMk
    (closedNonlinearRemainder_family_continuous hb q hq c (fun t=>(z t).1) hqc hcc hzc.fst)

/-- In particular this is the requested full joint map at fixed p, with
q=kappa*p varying on its genuine exponent domain. -/
theorem closedNonlinearPair_joint_continuous {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {p:ℝ} (hp:1 < p) :
    Continuous (fun t: {κ:ℝ // 1 < κ*p} ×
      (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))) =>
      closedNonlinearPair hb p ((t.1:ℝ)*p) hp t.1.property t.2.1.1 t.2.1.2 t.2.2) := by
  exact closedNonlinearPair_family_continuous
    (T := {κ:ℝ // 1 < κ*p} ×
      (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))))
    hb (fun _=>p) (fun t=>(t.1:ℝ)*p)
    (fun _=>hp) (fun t=>t.1.property) (fun t=>t.2.1.1) (fun t=>t.2.1.2) (fun t=>t.2.2)
    continuous_const ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    continuous_snd.fst.fst continuous_snd.fst.snd continuous_snd.snd

end RadialPower.NonlinearFixedPoint
