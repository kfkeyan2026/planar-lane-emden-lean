import ProjectionPartialDifferenceApproximation
import ProjectionSmoothDifferenceConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Strong L2 convergence of actual difference quotients of an arbitrary L2
function with one actual L2 weak partial. Smooth approximation and the proved
uniform error estimate remove all smoothness, support and trace assumptions. -/
theorem weakPartial_difference_tendsto {f g : E → ℝ} {i : Fin d}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hd : DeGiorgi.HasWeakPartialDeriv i g f univ) :
    Tendsto (fun h : ℝ => eLpNorm (fun x => differenceQuotient i h f x-g x) 2 volume)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨φ,hφ,hφLp,hDφLp,_,hDlim⟩ := exists_smooth_partial_L2_approx hf hg hd
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases htop : ε=∞
  · exact .of_forall fun _ => by simp [htop]
  let εr := ε.toReal
  have hεr : 0 < εr := ENNReal.toReal_pos hε.ne' htop
  have hsmall : 0 < ENNReal.ofReal (εr/3) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨n,hn⟩ := (hDlim.eventually_lt_const hsmall).exists
  have hsmooth := tendsto_eLpNorm_differenceQuotient_sub_partialDeriv
    ((hφ n).of_le (by simp)) (hφLp n) i (hDφLp n)
  filter_upwards [hsmooth.eventually_lt_const hsmall,self_mem_nhdsWithin] with h hh hne
  calc
    _ ≤ eLpNorm (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)-g x) 2 volume +
        eLpNorm (fun x => differenceQuotient i h (φ n) x-fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) 2 volume +
        eLpNorm (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)-g x) 2 volume :=
      weakPartial_difference_error_bound hf hg hd ((hφ n).of_le (by simp)) (hφLp n) (hDφLp n) hne
    _ ≤ ENNReal.ofReal (εr/3)+ENNReal.ofReal (εr/3)+ENNReal.ofReal (εr/3) :=
      add_le_add (add_le_add hn.le hh.le) hn.le
    _ = ε := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ εr/3) (by positivity : 0 ≤ εr/3),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ εr/3+εr/3) (by positivity : 0 ≤ εr/3)]
      have he : εr/3+εr/3+εr/3=εr := by ring
      rw [he,ENNReal.ofReal_toReal htop]

end RadialPower.ProjectionBoundaryRegularity
