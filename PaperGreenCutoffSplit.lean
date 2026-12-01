import PaperGreenRemainder
import PaperClosureGreenConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open scoped Topology
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
private abbrev J := complexPlaneIsometry

theorem perron_green_boundary (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x y : P} (hx : x ∈ frontier D.region) (hy : y ∈ D.region) :
    Perron.green D hg x y=0 := by
  have hy' : J.symm y ∈ (Perron.domain D hg).region := by
    change J (J.symm y) ∈ D.region
    rwa [J.apply_symm_apply]
  apply PDELibNextR25.PlanarGreenRobin.kernel_boundary hy'
  change J.symm x ∈ frontier (J.toHomeomorph ⁻¹' D.region)
  rw [←J.toHomeomorph.preimage_frontier]
  change J (J.symm x) ∈ frontier D.region
  simpa only [J.apply_symm_apply] using hx

theorem kernel_eq_green_on_closure (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x y : P} (hx : x ∈ closure D.region) (hy : y ∈ D.region) (hne : x ≠ y) :
    K D hg (x,y)=Perron.green D hg x y := by
  by_cases hi : x ∈ D.region
  · exact indicator_of_mem (show (x,y) ∈ offDiagonal D from ⟨hi,hy,hne⟩) _
  · have hfront : x ∈ frontier D.region := ⟨hx,by simpa only [D.isOpen.interior_eq] using hi⟩
    have hn : (x,y) ∉ offDiagonal D := fun h => hi h.1
    rw [K,indicator_of_notMem hn,perron_green_boundary D hg hfront hy]

theorem potential_cutoff_eq (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (χ f : P → ℝ) {x : P} (hx : x ∈ closure D.region) (hχx : x ∉ tsupport χ) :
    potential D hg (fun y => χ y*f y) x=
      ∫ y in D.region, χ y*Perron.green D hg x y*f y := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
  by_cases he : x=y
  · subst y
    rw [image_eq_zero_of_notMem_tsupport hχx]
    ring
  · rw [kernel_eq_green_on_closure D hg hx hy he]
    ring

theorem potential_cutoff_split (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (χ f : P → ℝ) (hχ : Continuous χ)
    (hχb : ∀ y ∈ D.region, χ y ∈ Icc (0:ℝ) 1)
    (hf : AEStronglyMeasurable f (volume.restrict D.region))
    {M : ℝ} (hM : ∀ᵐ y ∂volume.restrict D.region, |f y| ≤ M)
    {x : P} (hx : x ∈ closure D.region) :
    potential D hg f x=potential D hg (fun y => χ y*f y) x+
      potential D hg (fun y => (1-χ y)*f y) x := by
  obtain ⟨_,_,hbound⟩ := uniform_integral_kernel_bound D hg
  have hi := (hbound x hx).1
  have hcut : ∀ᵐ y ∂volume.restrict D.region, |χ y*f y| ≤ M := by
    filter_upwards [hM,ae_restrict_mem D.isOpen.measurableSet] with y hy hyΩ
    rw [abs_mul,abs_of_nonneg (hχb y hyΩ).1]
    exact (mul_le_mul_of_nonneg_right (hχb y hyΩ).2 (abs_nonneg _)).trans (by simpa using hy)
  have hrest : ∀ᵐ y ∂volume.restrict D.region, |(1-χ y)*f y| ≤ M := by
    filter_upwards [hM,ae_restrict_mem D.isOpen.measurableSet] with y hy hyΩ
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hχb y hyΩ).2)]
    exact (mul_le_mul_of_nonneg_right (by linarith [(hχb y hyΩ).1] : 1-χ y ≤ 1)
      (abs_nonneg _)).trans (by simpa using hy)
  have hci : IntegrableOn (fun y => K D hg (x,y)*(χ y*f y)) D.region :=
    hi.mul_bdd (hχ.aestronglyMeasurable.mul hf) (by simpa only [Real.norm_eq_abs] using hcut)
  have hri : IntegrableOn (fun y => K D hg (x,y)*((1-χ y)*f y)) D.region :=
    hi.mul_bdd ((continuous_const.sub hχ).aestronglyMeasurable.mul hf)
      (by simpa only [Real.norm_eq_abs] using hrest)
  change _=(∫ y in D.region, K D hg (x,y)*(χ y*f y))+
    (∫ y in D.region, K D hg (x,y)*((1-χ y)*f y))
  rw [←integral_add hci hri]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

theorem cutoff_remainder_potentials_vanish (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (χ : P → ℝ) (hχ : Continuous χ)
    (hχb : ∀ y ∈ D.region, χ y ∈ Icc (0:ℝ) 1)
    (f : ℕ → P → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict D.region))
    (hsmall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ D.region,
      χ y ≠ 1 → |f n y| ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ closure D.region,
      |potential D hg (fun y => (1-χ y)*f n y) x| < ε := by
  apply uniformly_small_source_potentials D hg _
    (fun n => (continuous_const.sub hχ).aestronglyMeasurable.mul (hf n))
  intro ε hε
  filter_upwards [hsmall ε hε] with n hn
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
  change |(1-χ y)*f n y| ≤ ε
  by_cases hone : χ y=1
  · simpa only [hone,sub_self,zero_mul,abs_zero] using hε.le
  · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hχb y hy).2)]
    exact (mul_le_mul_of_nonneg_right (by linarith [(hχb y hy).1] : 1-χ y ≤ 1)
      (abs_nonneg _)).trans (by simpa using hn y hy hone)

end PlanarArxiv.GreenOperator
