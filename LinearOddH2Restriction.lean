import LinearGraphOddLowerSource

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

theorem oddExtension_restrict_ae (f : E → ℝ) :
    oddExtension f =ᵐ[volume.restrict HP] f := by
  filter_upwards [ae_restrict_mem upperHalfPlane_measurable] with x hx
  exact if_pos hx

theorem evenExtension_restrict_ae (f : E → ℝ) :
    evenExtension f =ᵐ[volume.restrict HP] f := by
  filter_upwards [ae_restrict_mem upperHalfPlane_measurable] with x hx
  exact congrArg f (foldNormal_eq_self (le_of_lt hx))

theorem oddReflectionWitness_gradient_restrict_ae {u : E → ℝ}
    (hu : DeGiorgi.MemH01 u HP) (w : DeGiorgi.MemW1pWitness 2 u HP) (i : Fin 2) :
    (fun x => (oddReflectionWitness hu w).weakGrad x i) =ᵐ[volume.restrict HP]
      fun x => w.weakGrad x i := by
  fin_cases i
  · apply EventuallyEq.trans _ (oddExtension_restrict_ae _)
    exact Eventually.of_forall (oddReflectionWitness_gradient_zero hu w)
  · apply EventuallyEq.trans _ (evenExtension_restrict_ae _)
    exact ae_restrict_of_ae (oddReflectionWitness_gradient_one hu w)

theorem oddH2DerivativeWitnesses_restrict_ae {u : E → ℝ} (hu : DeGiorgi.MemH01 u HP)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP)
    (i j : Fin 2) :
    (fun x => (oddH2DerivativeWitnesses hu w ht wd i).weakGrad x j) =ᵐ[volume.restrict HP]
      fun x => (wd i).weakGrad x j := by
  fin_cases i <;> fin_cases j
  · apply EventuallyEq.trans _ (oddExtension_restrict_ae _)
    exact Eventually.of_forall (oddH2DerivativeWitnesses_zero_zero hu w ht wd)
  · apply EventuallyEq.trans _ (evenExtension_restrict_ae _)
    exact ae_restrict_of_ae (oddH2DerivativeWitnesses_zero_one hu w ht wd)
  · apply EventuallyEq.trans _ (evenExtension_restrict_ae _)
    exact Eventually.of_forall (oddH2DerivativeWitnesses_one_zero hu w ht wd)
  · apply EventuallyEq.trans _ (oddExtension_restrict_ae _)
    exact Eventually.of_forall (oddH2DerivativeWitnesses_one_one hu w ht wd)

/-- Restricting the true whole-plane H2 embedding retains the original
half-plane weak gradient and gives an actual higher W1,p witness. -/
theorem compact_oddH2_even_first (n : ℕ) (hn : 1 ≤ n)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u HP) (huc : HasCompactSupport u)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP) :
    ∃ wp : DeGiorgi.MemW1pWitness (2*n : ℕ) u HP, wp.weakGrad = w.weakGrad := by
  have hs := oddExtension_hasCompactSupport huc
  obtain ⟨wp,he⟩ := wholePlane_compactH2_even_first n hn hs
    (fun x hx => image_eq_zero_of_notMem_tsupport hx)
    (oddReflectionWitness hu w) (oddH2DerivativeWitnesses hu w ht wd)
  have huLp : MemLp (oddExtension u) (2*n : ℕ) volume := by
    simpa only [Measure.restrict_univ] using wp.memLp
  refine ⟨{
    memLp := (memLp_congr_ae (oddExtension_restrict_ae u)).mp (huLp.restrict HP)
    weakGrad := w.weakGrad
    weakGrad_component_memLp := ?_
    isWeakGrad := w.isWeakGrad },rfl⟩
  intro i
  have hgrad : MemLp (fun x => (oddReflectionWitness hu w).weakGrad x i) (2*n : ℕ) volume := by
    simpa only [he,Measure.restrict_univ] using wp.weakGrad_component_memLp i
  exact (memLp_congr_ae (oddReflectionWitness_gradient_restrict_ae hu w i)).mp (hgrad.restrict HP)

end RadialPower.ProjectedLinear
