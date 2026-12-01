import FiniteExpansionFiniteSourceRemainder
import FinitePowerGlobalLogLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- The complete logarithmic norm, including the weighted actual radial
derivative, has a genuine quadratic reciprocal-exponent remainder. This is
local in the limiting initial value and fixed ratio. -/
theorem finite_power_full_log_quadratic_remainder (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      ∀ a : PowerSolution (1/ρ) (κ/ρ) s,
      radialLogNorm (fun r => a.u r-(family s).u r-ρ*(firstCorrector (family s) hs κ).X r)+
      radialLogNorm (fun r => a.v r-(family s).v r-ρ*(firstCorrector (family s) hs κ).Y r) ≤ C*ρ^2 := by
  obtain ⟨δ,C,hδ,hC,hsrc⟩ := finite_power_source_quadratic_remainder family hs hκ
  refine ⟨δ,2*C,hδ,by positivity,?_⟩
  intro ρ hρ hρδ a
  have hi := hsrc ρ hρ hρδ a
  let L := firstCorrector (family s) hs κ
  have hX := (a.equation_u.sub (family s).equation_u).sub (L.equation_X.const_mul ρ)
  have hY := (a.equation_v.sub (family s).equation_v).sub (L.equation_Y.const_mul ρ)
  have hUX := hX.log_norm_of_majorant (fun r _ => abs_nonneg _) hi.1 (fun r hr => by
    have hid := ((family s).ratioBranchCoefficient_eq_firstCorrector hs hκ r hr.le).2
    have he : -powerSource (1/ρ) (a.v r)- -Real.exp ((family s).v r)-
        ρ*(correctorForcingX (family s) r-Real.exp ((family s).v r)*L.Y r)=
      -(powerSource (1/ρ) (a.v r)-Real.exp ((family s).v r)-ρ*(family s).coefficientSourceV hs κ r) := by
      dsimp only [Solution.coefficientSourceV,correctorForcingX]
      rw [hid]
      dsimp only [L]
      ring
    rw [he,abs_neg])
  have hVY := hY.log_norm_of_majorant (fun r _ => abs_nonneg _) hi.2.1 (fun r hr => by
    have hid := ((family s).ratioBranchCoefficient_eq_firstCorrector hs hκ r hr.le).1
    have he : -powerSource (κ/ρ) (a.u r)- -Real.exp ((family s).u r)-
        ρ*(correctorForcingY (family s) κ r-Real.exp ((family s).u r)*L.X r)=
      -(powerSource (κ/ρ) (a.u r)-Real.exp ((family s).u r)-ρ*(family s).coefficientSourceU hs κ r) := by
      dsimp only [Solution.coefficientSourceU,correctorForcingY]
      rw [hid]
      dsimp only [L]
      ring
    rw [he,abs_neg])
  simp only [a.initial_u,(family s).initial_u,L.initial_X,sub_self,mul_zero,abs_zero,zero_add] at hUX
  simp only [a.initial_v,(family s).initial_v,L.initial_Y,sub_self,mul_zero,abs_zero,zero_add] at hVY
  have hh := add_le_add hUX hVY
  change radialLogNorm (fun r => a.u r-(family s).u r-ρ*L.X r)+
    radialLogNorm (fun r => a.v r-(family s).v r-ρ*L.Y r) ≤ _ at hh
  nlinarith [hi.2.2]

end RadialPower

#print axioms RadialPower.finite_power_full_log_quadratic_remainder
