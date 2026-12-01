import LinearCompactHessianEven

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual double Riesz transform in physical Euclidean coordinates. -/
def physicalHessianLp (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (i j : Fin 2) :
    Lp ℝ (2*n : ℕ) (volume : Measure E) →L[ℝ]
      Lp ℝ (2*n : ℕ) (volume : Measure E) :=
  (euclideanPlaneLp (2*n : ℕ)).toContinuousLinearMap.comp
    ((directionalHilbertAverageLp n hn j).comp
      ((directionalHilbertAverageLp n hn i).comp
        (planeEuclideanLp (2*n : ℕ)).toContinuousLinearMap))

theorem physicalHessianLp_apply (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (i j : Fin 2)
    (F : Lp ℝ (2*n : ℕ) (volume : Measure E)) :
    physicalHessianLp n hn i j F = euclideanPlaneLp (2*n : ℕ)
      (directionalHilbertAverageLp n hn j
        (directionalHilbertAverageLp n hn i (planeEuclideanLp (2*n : ℕ) F))) := rfl

theorem physicalHessianLp_uniform_bound (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : Fin 2, ‖physicalHessianLp n hn i j‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := directionalHilbertAverageLp_double_uniform_bound n hn
  refine ⟨C,hC,fun i j => ContinuousLinearMap.opNorm_le_bound _ hC.le ?_⟩
  intro F
  rw [physicalHessianLp_apply,euclideanPlaneLp_norm]
  simpa only [planeEuclideanLp_norm] using hb i j (planeEuclideanLp (2*n : ℕ) F)

theorem physicalHessianLp_compatible_two (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] (i j : Fin 2)
    {f : E → ℝ} (hf2 : MemLp f 2 volume) (hfp : MemLp f (2*n : ℕ) volume) :
    (physicalHessianLp 1 (by omega) i j (hf2.toLp f) : E → ℝ) =ᵐ[volume]
      (physicalHessianLp n hn i j (hfp.toLp f) : E → ℝ) := by
  let g := f ∘ euclideanPlaneEquiv.symm
  have hg2 : MemLp g 2 μ := hf2.comp_measurePreserving planeEuclidean_measurePreserving
  have hgp : MemLp g (2*n : ℕ) μ :=
    hfp.comp_measurePreserving planeEuclidean_measurePreserving
  have ht2 : planeEuclideanLp (2*1 : ℕ) (hf2.toLp f) = hg2.toLp g :=
    Lp.toLp_compMeasurePreserving hf2 planeEuclidean_measurePreserving
  have htp : planeEuclideanLp (2*n : ℕ) (hfp.toLp f) = hgp.toLp g :=
    Lp.toLp_compMeasurePreserving hfp planeEuclidean_measurePreserving
  rw [physicalHessianLp_apply,physicalHessianLp_apply,ht2,htp]
  have h := directionalHilbertAverageLp_double_compatible_two n hn i j hg2 hgp
  have hp := euclideanPlane_measurePreserving.quasiMeasurePreserving.ae_eq_comp h
  apply (Lp.coeFn_compMeasurePreserving _ euclideanPlane_measurePreserving).trans
  exact hp.trans (Lp.coeFn_compMeasurePreserving _ euclideanPlane_measurePreserving).symm

/-- For the same actual compact H2 witnesses, the physical L2 operator
recovers their actual Hessian, rather than an independent formal symbol. -/
theorem physicalHessianLp_compactH2 {u : E → ℝ} (K : Set E)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0) (i j : Fin 2) :
    let F := compactH2NegativeLaplacian K w wd
    let hF := compactH2NegativeLaplacian_memLp K w wd hK
    (physicalHessianLp 1 (by omega) i j (hF.toLp F) : E → ℝ) =ᵐ[volume]
      fun x => (wd i).weakGrad x j := by
  dsimp only
  let F := compactH2NegativeLaplacian K w wd
  let H := compactH2Second K w wd i j
  have hF := compactH2NegativeLaplacian_memLp K w wd hK
  have hH := compactH2Second_memLp K w wd hK i j
  have hFp := hF.comp_measurePreserving planeEuclidean_measurePreserving
  have hHp := hH.comp_measurePreserving planeEuclidean_measurePreserving
  have ht : planeEuclideanLp (2*1 : ℕ) (hF.toLp F) = hFp.toLp (F ∘ euclideanPlaneEquiv.symm) :=
    Lp.toLp_compMeasurePreserving hF planeEuclidean_measurePreserving
  have he := compactH2Second_eq_directionalRiesz K w wd hK hu i j
  change hHp.toLp (H ∘ euclideanPlaneEquiv.symm) =
    directionalHilbertAverageLp 1 (by omega) j
      (directionalHilbertAverageLp 1 (by omega) i
        (hFp.toLp (F ∘ euclideanPlaneEquiv.symm))) at he
  change (physicalHessianLp 1 (by omega) i j (hF.toLp F) : E → ℝ) =ᵐ[volume] _
  rw [physicalHessianLp_apply,ht,← he]
  apply (Lp.coeFn_compMeasurePreserving _ euclideanPlane_measurePreserving).trans
  have hp := euclideanPlane_measurePreserving.quasiMeasurePreserving.ae_eq_comp hHp.coeFn_toLp
  apply hp.trans
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
    (compactH2Second_ae K w wd hK hu i j).symm

end RadialPower.ProjectedLinear
