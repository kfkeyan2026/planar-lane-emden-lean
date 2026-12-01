import ProjectionWeakDataSupport
import ProjectionRemainderLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionWeak

/-- Genuine linear decomposition of a harmonic replacement, with the zero
trace proved from agreement on a boundary neighbourhood. -/
theorem weak_replacement_decomposition {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u g r H R : Plane → ℝ} (hu : ContDiff ℝ 1 u)
    (hg : ContDiff ℝ 1 g) (hr : ContDiff ℝ 1 r) (a b : ℝ)
    {ξ : Plane} {d : ℝ} (hball : Metric.closedBall ξ d ⊆ Ω)
    (heq : EqOn u (fun x => b+a*g x+r x) (Metric.closedBall ξ d)ᶜ)
    (hH : IsWeakHarmonic Ω H) (hR : IsWeakHarmonic Ω R)
    (hHg : DeGiorgi.MemH01 (fun x => H x-g x) Ω)
    (hRr : DeGiorgi.MemH01 (fun x => R x-r x) Ω) :
    IsWeakHarmonic Ω (fun x => b+a*H x+R x) ∧
      DeGiorgi.MemH01 (fun x => b+a*H x+R x-u x) Ω := by
  have hdata : ContDiff ℝ 1 (fun x => b+a*g x+r x) :=
    (contDiff_const.add (contDiff_const.mul hg)).add hr
  have hzero := contDiff_difference_memH01 hΩ hΩb hdata hu hball heq.symm
  refine ⟨((isWeakHarmonic_const hΩ hΩb b).add hΩ (hH.smul hΩ a)).add hΩ hR,?_⟩
  convert ((hHg.smul a).add hRr).add hzero using 1
  ext x
  ring

end RadialPower.ProjectionWeak

namespace RadialPower.ProjectionCell
open ProjectionSpatial ProjectionTail

/-- Literal algebraic boundary-neighbourhood decomposition for both original
physical cells, using the actual amplitudes, logarithmic lifting and remainder. -/
theorem physical_cells_boundary_decomposition {p κ s : ℝ}
    (a : PowerSolution p (κ*p) s) (ell : ℝ) (ξ : Plane)
    {d : ℝ} (hd : 0 < d) {x : Plane} (hx : d/2 ≤ ‖x-ξ‖) :
    let L := p*concentrationRate κ+ell
    let A := amplitudeU p (κ*p) L
    let B := amplitudeV p (κ*p) L
    let δ := Real.exp (-L)
    (A/(κ*p))*((κ*p)+a.u (δ⁻¹*‖x-ξ‖)) =
      (A/(κ*p))*((κ*p)+tailC a-massA a*L)+
      (A/(κ*p))*(2*Real.pi*massA a)*logBoundaryDatum ξ d hd x+
      exteriorCutoff ξ d hd x*physicalRemainderU a ell ξ x ∧
    (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖)) =
      (B/p)*(p+tailD a-massB a*L)+
      (B/p)*(2*Real.pi*massB a)*logBoundaryDatum ξ d hd x+
      exteriorCutoff ξ d hd x*physicalRemainderV a ell ξ x := by
  dsimp only
  have hn : 0 < ‖x-ξ‖ := lt_of_lt_of_le (by linarith : 0 < d/2) hx
  have hlog : Real.log (‖x-ξ‖/Real.exp (-(p*concentrationRate κ+ell))) =
      Real.log ‖x-ξ‖+(p*concentrationRate κ+ell) := by
    rw [Real.log_div hn.ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
  simp only [logBoundaryDatum,physicalRemainderU,physicalRemainderV,
    exteriorCutoff_eq_one hd hx,one_mul,logTailRemainder,hlog]
  constructor <;> rw [← div_eq_inv_mul] <;> field_simp [Real.pi_ne_zero] <;> ring

end RadialPower.ProjectionCell

#print axioms RadialPower.ProjectionWeak.weak_replacement_decomposition
#print axioms RadialPower.ProjectionCell.physical_cells_boundary_decomposition
