import ProjectionWeakVariationalPoisson
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ENNReal

namespace RadialPower.Nondegenerate

open ProjectionWeak

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem weak_coupled_kernel_forcing_orthogonal
    {Ω : Set E} {a b u v U V F G : E → ℝ}
    (hu : IsH01Poisson Ω (fun x => a x * v x) u)
    (hv : IsH01Poisson Ω (fun x => b x * u x) v)
    (hU : IsH01Poisson Ω (fun x => a x * V x + F x) U)
    (hV : IsH01Poisson Ω (fun x => b x * U x + G x) V)
    (hF : IntegrableOn (fun x => F x * v x) Ω)
    (hG : IntegrableOn (fun x => G x * u x) Ω) :
    (∫ x in Ω, G x * u x) + (∫ x in Ω, F x * v x) = 0 := by
  let wu := DeGiorgi.MemW1p.someWitness hu.1.1
  let wv := DeGiorgi.MemW1p.someWitness hv.1.1
  let wU := DeGiorgi.MemW1p.someWitness hU.1.1
  let wV := DeGiorgi.MemW1p.someWitness hV.1.1
  have huV := hu.2 wu V hV.1 wV
  have hvU := hv.2 wv U hU.1 wU
  have hUv := hU.2 wU v hv.1 wv
  have hVu := hV.2 wV u hu.1 wu
  have hforcedU :
      (∫ x in Ω, ⟪wU.weakGrad x, wv.weakGrad x⟫_ℝ) =
        (∫ x in Ω, a x * v x * V x) +
          (∫ x in Ω, F x * v x) := by
    calc
      (∫ x in Ω, ⟪wU.weakGrad x, wv.weakGrad x⟫_ℝ) =
          ∫ x in Ω, (a x * V x + F x) * v x := hUv.2
      _ = ∫ x in Ω, a x * v x * V x + F x * v x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by ring)
      _ = (∫ x in Ω, a x * v x * V x) +
          (∫ x in Ω, F x * v x) := integral_add huV.1 hF
  have hforcedV :
      (∫ x in Ω, ⟪wV.weakGrad x, wu.weakGrad x⟫_ℝ) =
        (∫ x in Ω, b x * u x * U x) +
          (∫ x in Ω, G x * u x) := by
    calc
      (∫ x in Ω, ⟪wV.weakGrad x, wu.weakGrad x⟫_ℝ) =
          ∫ x in Ω, (b x * U x + G x) * u x := hVu.2
      _ = ∫ x in Ω, b x * u x * U x + G x * u x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by ring)
      _ = (∫ x in Ω, b x * u x * U x) +
          (∫ x in Ω, G x * u x) := integral_add hvU.1 hG
  have hBA :
      (∫ x in Ω, b x * u x * U x) =
        (∫ x in Ω, a x * v x * V x) +
          (∫ x in Ω, F x * v x) := by
    calc
      (∫ x in Ω, b x * u x * U x) =
          ∫ x in Ω, ⟪wv.weakGrad x, wU.weakGrad x⟫_ℝ := hvU.2.symm
      _ = ∫ x in Ω, ⟪wU.weakGrad x, wv.weakGrad x⟫_ℝ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => real_inner_comm _ _)
      _ = (∫ x in Ω, a x * v x * V x) +
          (∫ x in Ω, F x * v x) := hforcedU
  have hAB :
      (∫ x in Ω, a x * v x * V x) =
        (∫ x in Ω, b x * u x * U x) +
          (∫ x in Ω, G x * u x) := by
    calc
      (∫ x in Ω, a x * v x * V x) =
          ∫ x in Ω, ⟪wu.weakGrad x, wV.weakGrad x⟫_ℝ := huV.2.symm
      _ = ∫ x in Ω, ⟪wV.weakGrad x, wu.weakGrad x⟫_ℝ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => real_inner_comm _ _)
      _ = (∫ x in Ω, b x * u x * U x) +
          (∫ x in Ω, G x * u x) := hforcedV
  linarith

end RadialPower.Nondegenerate
