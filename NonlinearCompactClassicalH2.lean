import NonlinearClassicalHessianLp
import NonlinearNormalizedSpatialSobolev
import LinearCompactHessianEven
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (1 ≤ ((2*1 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A compact classical C2 function has a genuine W22 bound controlled by
its value, first derivative and actual Laplacian. The Hessian estimate is
derived from the proved whole-plane Riesz estimate. -/
theorem compact_classical_w22_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, ContDiff ℝ 2 f → HasCompactSupport f →
      HasActualW22Bound f univ
        (C*(lpNorm f 2 volume+lpNorm (fderiv ℝ f) 2 volume+
          lpNorm (Laplacian.laplacian f) 2 volume)) := by
  obtain ⟨C,hC,hbound⟩ := compactH2_hessian_even_bound 1 (by norm_num)
  refine ⟨4*C+5,by positivity,?_⟩
  intro f hf hfc
  have h0 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have h1 : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have h2 : MemLp (fun x => iteratedFDeriv ℝ 2 f x) 2 volume :=
    (hf.continuous_iteratedFDeriv (by norm_num)).memLp_of_hasCompactSupport
      (hfc.iteratedFDeriv 2)
  have h0' : MemLp f 2 (volume.restrict univ) := by simpa only [Measure.restrict_univ] using h0
  have h1' : MemLp (fderiv ℝ f) 2 (volume.restrict univ) := by simpa only [Measure.restrict_univ] using h1
  have h2' : MemLp (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict univ) := by
    simpa only [Measure.restrict_univ] using h2
  let w := classicalL2Witness isOpen_univ (hf.of_le (by norm_num)).contDiffOn h0' h1'
  let wd := classicalSecondL2Witness isOpen_univ hf.contDiffOn h1' h2'
  let K := tsupport f
  have hK : IsCompact K := hfc
  have hs : ∀x,x∉K → f x=0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have htrace : compactH2NegativeLaplacian K w wd =ᵐ[volume]
      (fun x => -Laplacian.laplacian f x) := by
    filter_upwards [compactH2Second_ae K w wd hK hs 0 0,
      compactH2Second_ae K w wd hK hs 1 1] with x hx hy
    unfold compactH2NegativeLaplacian
    rw [←hx,←hy,ProjectionWeak.laplacian_eq_coordinate_sum hf.contDiffAt]
    simp only [Fin.sum_univ_two]
    rfl
  have hLapNorm : (eLpNorm (compactH2NegativeLaplacian K w wd) 2 volume).toReal =
      lpNorm (Laplacian.laplacian f) 2 volume := by
    rw [eLpNorm_congr_ae htrace]
    change (eLpNorm (-(Laplacian.laplacian f)) 2 volume).toReal = _
    rw [eLpNorm_neg]
    exact toReal_eLpNorm (show Continuous (Laplacian.laplacian f) from
      continuous_iff_continuousAt.mpr (fun x => (hf.contDiffAt (x:=x)).continuousAt_laplacian)).aestronglyMeasurable
  have hentry (i j : Fin 2) : l2Size univ (fun x => (wd i).weakGrad x j) ≤
      C*lpNorm (Laplacian.laplacian f) 2 volume := by
    have hi := (hbound K w wd hK hs
      (by simpa only [Nat.mul_one,Nat.cast_ofNat] using
        compactH2NegativeLaplacian_memLp K w wd hK) i j).2
    simpa only [Nat.mul_one,Nat.cast_ofNat,l2Size,Measure.restrict_univ,hLapNorm] using hi
  have hfirst (i : Fin 2) : l2Size univ (fun x => w.weakGrad x i) ≤
      lpNorm (fderiv ℝ f) 2 volume := by
    have hh := classicalPartial_lpNorm_le isOpen_univ
      (hf.of_le (by norm_num)).contDiffOn h1' i
    change l2Size univ (classicalPartial f i) ≤ _
    rw [l2Size,toReal_eLpNorm (classicalPartial_memLp isOpen_univ
      (hf.of_le (by norm_num)).contDiffOn h1' i).aestronglyMeasurable]
    simpa only [Measure.restrict_univ] using hh
  refine ⟨w,wd,?_⟩
  have hu : l2Size univ f=lpNorm f 2 volume := by
    simp only [l2Size,Measure.restrict_univ,toReal_eLpNorm h0.aestronglyMeasurable]
  have hgrad : ∀i : Fin 2,l2Size univ (fun x => (wd i).weakGrad x 0)+
      l2Size univ (fun x => (wd i).weakGrad x 1) ≤
      2*C*lpNorm (Laplacian.laplacian f) 2 volume := by
    intro i
    linarith [hentry i 0,hentry i 1]
  change w12Size w+∑i : Fin 2,w12Size (wd i) ≤ _
  simp only [w12Size,Fin.sum_univ_two,hu]
  have hn0 := lpNorm_nonneg (f:=f) (p:=2) (μ:=volume)
  have hn1 := lpNorm_nonneg (f:=fderiv ℝ f) (p:=2) (μ:=volume)
  have hnL := lpNorm_nonneg (f:=Laplacian.laplacian f) (p:=2) (μ:=volume)
  have hfirst' (i : Fin 2) : l2Size univ (classicalPartial f i) ≤
      lpNorm (fderiv ℝ f) 2 volume := hfirst i
  nlinarith [hfirst 0,hfirst 1,hfirst' 0,hfirst' 1,hgrad 0,hgrad 1]

end RadialPower.Residual.Spatial
