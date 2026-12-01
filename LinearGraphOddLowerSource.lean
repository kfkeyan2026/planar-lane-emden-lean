import LinearWholePlaneH2Embedding
import LinearGraphOddEquation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

def graphOddLowerSource (χ : ℝ → ℝ) (g V : E → ℝ) : E → ℝ :=
  oddExtension (fun y => g y-deriv (deriv χ) (y 0)*V y)

theorem graphOddLowerSource_memLp {p : ℝ≥0∞} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {g V : E → ℝ} (hg : MemLp g p (volume.restrict HP))
    (hV : MemLp V p (volume.restrict HP)) :
    MemLp (graphOddLowerSource χ g V) p volume := by
  have hd : Continuous (deriv (deriv χ)) := hχ.deriv'.continuous_deriv_one
  obtain ⟨D,hD⟩ := hd.bounded_above_of_compact_support hc.deriv.deriv
  have hb : MemLp (fun x : E => deriv (deriv χ) (x 0)) ∞ (volume.restrict HP) := by
    apply memLp_top_of_bound (hd.comp (by fun_prop)).aestronglyMeasurable D
    exact Eventually.of_forall (fun x => hD (x 0))
  exact oddExtension_memLp (hg.sub (hV.mul' hb))

/-- The lower-order normal gradient gains all even exponents from the
already proved compact H2 regularity, without higher Hessian assumptions. -/
theorem compact_oddH2_normalGradient_memLp (n : ℕ) (hn : 1 ≤ n)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u HP) (huc : HasCompactSupport u)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP) :
    MemLp (fun x => w.weakGrad x 1) (2*n : ℕ) (volume.restrict HP) := by
  have hs := oddExtension_hasCompactSupport huc
  obtain ⟨wp,he⟩ := wholePlane_compactH2_even_first n hn hs
    (fun x hx => image_eq_zero_of_notMem_tsupport hx)
    (oddReflectionWitness hu w) (oddH2DerivativeWitnesses hu w ht wd)
  have hgrad : MemLp (fun x => (oddReflectionWitness hu w).weakGrad x 1) (2*n : ℕ) volume := by
    simpa only [he,Measure.restrict_univ] using wp.weakGrad_component_memLp 1
  have hv := (memLp_congr_ae (oddReflectionWitness_gradient_one hu w)).mp hgrad
  have hr : evenExtension (fun x => w.weakGrad x 1) =ᵐ[volume.restrict HP]
      fun x => w.weakGrad x 1 := by
    filter_upwards [ae_restrict_mem upperHalfPlane_measurable] with x hx
    exact congrArg (fun y => w.weakGrad y 1) (foldNormal_eq_self (le_of_lt hx))
  exact (memLp_congr_ae hr).mp (hv.restrict HP)

theorem compact_oddH2_lowerSource_memLp (n : ℕ) (hn : 1 ≤ n)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u g : E → ℝ} (hu : DeGiorgi.MemH01 u HP) (huc : HasCompactSupport u)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP)
    (hg : MemLp g (2*n : ℕ) (volume.restrict HP)) :
    MemLp (graphOddLowerSource χ g (fun x => w.weakGrad x 1)) (2*n : ℕ) volume :=
  graphOddLowerSource_memLp hχ hc hg (compact_oddH2_normalGradient_memLp n hn hu huc w ht wd)

end RadialPower.ProjectedLinear
