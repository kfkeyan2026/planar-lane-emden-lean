import ProjectionPartialApproximation
import ProjectionNormalFluxRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A sharp difference bound for a single actual L2 weak partial on the whole
space. It follows from synchronous convolution approximation and FTC/Jensen;
neither a zero trace nor other weak derivatives are required. -/
theorem weakPartial_difference_bound {f g : E → ℝ} {i : Fin d}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hd : DeGiorgi.HasWeakPartialDeriv i g f univ) {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (differenceQuotient i h f) 2 volume ≤ eLpNorm g 2 volume := by
  obtain ⟨φ,hφ,hφLp,hφDLp,hφlim,hφDlim⟩ := exists_smooth_partial_L2_approx hf hg hd
  have hqmem (n : ℕ) : MemLp (differenceQuotient i h (φ n)) 2 volume := by
    simpa using memLp_differenceQuotient (Ω := univ) i h (fun _ => Iff.rfl)
      (by simpa using hφLp n)
  have hqf : MemLp (differenceQuotient i h f) 2 volume := by
    simpa using memLp_differenceQuotient (Ω := univ) i h (fun _ => Iff.rfl)
      (by simpa using hf)
  have hqlim : Tendsto (fun n => eLpNorm
      (fun x => differenceQuotient i h (φ n) x-differenceQuotient i h f x) 2 volume)
      atTop (𝓝 0) := by
    simpa using differenceQuotient_l2_approx (Ω := univ) i h (fun _ => Iff.rfl)
      (fun n => by simpa using hφLp n) (by simpa using hf) (by simpa using hφlim)
  have hnormq := eLpNorm_tendsto_of_l2_approx hqmem hqf hqlim
  have hnormg := eLpNorm_tendsto_of_l2_approx hφDLp hg hφDlim
  exact le_of_tendsto_of_tendsto hnormq hnormg (.of_forall fun n =>
    eLpNorm_differenceQuotient_le_eLpNorm_partialDeriv ((hφ n).of_le (by simp)) i hh)

end RadialPower.ProjectionBoundaryRegularity
