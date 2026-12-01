import TubeModulationGramEquiv
import PaperReducedActualTranslationGram
import LinearCanonicalTranslationGram

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric Residual
  ReducedEquations ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N → E)}

/-- Translation Gram of the approximate background alone. -/
def backgroundTranslationGram
    (d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ → ℝ) (i : Fin N) (l j : Fin 2) : ℝ :=
  (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*
    ∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*
      coordinatePartial (fun y => d.sumU y+d.sumV y) j x

theorem background_translation_gram_decomposition
    {d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
    (hρ : 0 < ρ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hcut : ∀ s,2*ρ ≤ s → χ s=0) (hinside : ∀ i,ball (d.ξ i) (4*ρ)⊆Ω)
    (i : Fin N) (l j : Fin 2) :
    backgroundTranslationGram d χ i l j=
      actualSingleCutoffGramEntry d.p d.κ (d.z i).2 (d.z i).1
        (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq) χ l j+
      (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*
        (∫ x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*
          coordinatePartial (actualPairProjectionError d i) j x) := by
  have hp : 0 < d.p := by linarith [d.hp]
  have hκ : 0 < d.κ := by
    by_contra hh
    have hh' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) hp.le
    linarith [d.hq]
  have hsub : closedBall (d.ξ i) (3*ρ)⊆Ω :=
    (closedBall_subset_ball (by linarith : 3*ρ < 4*ρ)).trans (hinside i)
  let cell := fun x => matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x+
    matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x
  have hcell : ContDiff ℝ 1 cell := ((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).1.add
    (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).2).of_le (by norm_num)
  have herror x (hx : x∈closedBall (d.ξ i) (3*ρ)) : ContDiffAt ℝ 1 (actualPairProjectionError d i) x :=
    (((actualPairProjectionError_contDiffOn d i).of_le (by norm_num)) x (hsub hx)).contDiffAt
      (hΩ.mem_nhds (hsub hx))
  have hQ : Continuous (d.testingWeight χ (i,l)) := translationTestingWeight_continuous hχ _ _ _
  have he : (fun y => d.sumU y+d.sumV y)=fun y => cell y+actualPairProjectionError d i y := by
    funext y
    dsimp only [cell,actualPairProjectionError]
    ring
  unfold backgroundTranslationGram
  rw [he,testing_derivative_add hQ (fun _ _ => hcell.contDiffAt) herror,mul_add]
  congr 1
  rw [←integral_const_mul]
  calc
    _ = ∫ x in ball (d.ξ i) (3*ρ),physicalSingleTranslationIntegrand
        (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq) χ
        (d.p*concentrationRate d.κ+(d.z i).1) (d.ξ i) l j x := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x _
      dsimp only [cell]
      rw [coordinatePartial_add
        ((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).1.differentiable (by norm_num) x)
        ((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).2.differentiable (by norm_num) x)]
      dsimp only [physicalSingleTranslationIntegrand,ActualLinearBackground.testingWeight,coordinatePartial]
      have hc := matched_physical_cells_identity d.p d.κ d.hp d.hq d.ξ d.z i
      rw [hc.1,hc.2]
      simp only [EuclideanSpace.basisFun_apply]
      ring
    _ = _ := physical_single_testing_ball_integral _ hp hκ hρ hcut (d.ξ i) l j

/-- The actual approximate background has the canonical Gram limit,
uniformly in every admissible background; no nonlinear correction is used. -/
theorem background_translation_gram_uniform_entries
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) (hρ : 0 < ρ)
    (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hm : 2 < m)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hχ01 : ∀ s,χ s∈Icc (0:ℝ) 1) (hcut : ∀ s,2*ρ ≤ s → χ s=0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ,0 < P ∧
      ∀ d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      (∀ i,ball (d.ξ i) (4*ρ)⊆Ω) → ∀ i:Fin N,∀ l j:Fin 2,
      |backgroundTranslationGram d χ i l j-
        (if l=j then canonicalTranslationGram d.κ else 0)| ≤ ε := by
  have hB : ∀ s,|χ s| ≤ 1 := fun s => by rw [abs_of_nonneg (hχ01 s).1]; exact (hχ01 s).2
  have hχ0 : χ 0=1 := (show χ =ᶠ[𝓝 (0:ℝ)] (fun _ => 1) from hnear).eq_of_nhds
  obtain ⟨PE,D,hPE,hD,hproj⟩ := actual_projection_normalized_gram_error_uniform
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hg) (K:=K)
    hk₀ hk hH hρ hCg hCr hm hχ hnear hB hcut
  choose PG hPG hfinite using fun l j:Fin 2 =>
    actual_single_cutoff_gram_uniform_entry hk₀ hk hH hχ.continuous hχ0 hχ01 l j (half_pos hε)
  let PF : ℝ := (∑l:Fin 2,∑j:Fin 2,|PG l j|)+1
  have hPF : 0 < PF := by dsimp only [PF]; positivity
  have hFG (l j:Fin 2) : PG l j ≤ PF := by
    have h₁ := Finset.single_le_sum (f:=fun j' : Fin 2 => |PG l j'|)
      (fun j' _ => abs_nonneg (PG l j')) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (f:=fun l' : Fin 2 => ∑j':Fin 2,|PG l' j'|)
      (fun l' _ => Finset.sum_nonneg (fun j' _ => abs_nonneg (PG l' j'))) (Finset.mem_univ l)
    dsimp only [PF]
    linarith [le_abs_self (PG l j)]
  let P : ℝ := max PF (max PE (2*D/ε))
  refine ⟨P,hPF.trans_le (le_max_left _ _),?_⟩
  intro d hpP hinside i l j
  have hp : 0 < d.p := by linarith [d.hp]
  have hpF := (le_max_left PF _).trans hpP
  have hpE := (le_max_left PE _).trans ((le_max_right PF _).trans hpP)
  have hps := (le_max_right PE _).trans ((le_max_right PF _).trans hpP)
  have hf := hfinite l j d.p d.κ (d.z i).2 (d.z i).1 ((hFG l j).trans hpF)
    d.hκ (d.hz i).2 (d.hz i).1 (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)
  have he := hproj d hpE hinside i l j
  have hsmall : D/d.p ≤ ε/2 := by
    have hs := (div_le_iff₀ hε).mp hps
    apply (div_le_iff₀ hp).mpr
    linarith
  rw [background_translation_gram_decomposition hρ hχ.continuous hcut hinside]
  have hh (u v g : ℝ) : |u+v-g| ≤ |u-g|+|v| := by
    have heq : u+v-g=(u-g)+v := by ring
    rw [heq]
    exact abs_add_le _ _
  exact (hh _ _ _).trans (by linarith)

end PlanarArxiv.Construction
