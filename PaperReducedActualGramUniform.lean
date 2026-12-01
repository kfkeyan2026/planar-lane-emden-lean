import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualTranslationGram
import LinearCanonicalTranslationGram

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- All four entries of the actual corrected translation Gram matrix have
the manuscript limit uniformly on the same matching branch. Neither a
matrix limit nor a bound on the correction's spatial gradient is assumed. -/
theorem actual_nonlinear_gram_uniform_entries {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m η C : ℝ}
    {K : Set (Fin N → E)}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) (hρ : 0 < ρ)
    (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hm : 2 < m) (hη : 0 < η) (hC : 0 ≤ C)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hχ01 : ∀ s,χ s∈Icc (0:ℝ) 1) (hcut : ∀ s,2*ρ ≤ s → χ s=0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ,0 < P ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      (∀ i,ball (d.ξ i) (4*ρ)⊆Ω) →
      ∀ a : ActualNonlinearCorrection d χ η C,∀ i:Fin N,∀ l j:Fin 2,
      |actualNonlinearTranslationGram d χ a i l j-
        (if l=j then canonicalTranslationGram d.κ else 0)| ≤ ε := by
  have hB : ∀ s,|χ s| ≤ 1 := fun s => by rw [abs_of_nonneg (hχ01 s).1]; exact (hχ01 s).2
  have hχ0 : χ 0=1 := (show χ =ᶠ[𝓝 (0:ℝ)] (fun _ => 1) from hnear).eq_of_nhds
  obtain ⟨PE,D,hPE,hD,hproj⟩ := actual_projection_normalized_gram_error_uniform
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (K:=K)
    hk₀ hk hH hρ hCg hCr hm hχ hnear hB hcut
  obtain ⟨PC,A,hPC,hA,hcorr⟩ := actual_correction_normalized_gram_error_uniform
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (H:=H) (Cg:=Cg) (Cr:=Cr) (m:=m) (K:=K)
    hk₀ hk hρ hη hχ hnear hB hcut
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
  let P : ℝ := max PF (max PE (max PC (2*(D+A*C)/ε)))
  refine ⟨P,hPF.trans_le (le_max_left _ _),?_⟩
  intro d hpP hinside a i l j
  have hp : 0 < d.p := by linarith [d.hp]
  have hpF := (le_max_left PF _).trans hpP
  have hpE := (le_max_left PE _).trans ((le_max_right PF _).trans hpP)
  have hpC := (le_max_left PC _).trans ((le_max_right PE _).trans ((le_max_right PF _).trans hpP))
  have hps := (le_max_right PC _).trans ((le_max_right PE _).trans ((le_max_right PF _).trans hpP))
  have hf := hfinite l j d.p d.κ (d.z i).2 (d.z i).1 ((hFG l j).trans hpF)
    d.hκ (d.hz i).2 (d.hz i).1 (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)
  have he := hproj d hpE hinside i l j
  have hc := hcorr d hpC hinside C hC a i l j
  have hsmall : D/d.p+A*C/d.p ≤ ε/2 := by
    have hs := (div_le_iff₀ hε).mp hps
    rw [←add_div]
    apply (div_le_iff₀ hp).mpr
    linarith
  rw [actual_nonlinear_translation_gram_decomposition hρ hχ.continuous hcut hinside a]
  have hh (u v w g : ℝ) : |u+v+w-g| ≤ |u-g|+|v|+|w| := by
    have heq : u+v+w-g=(u-g)+v+w := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  exact (hh _ _ _ _).trans (by linarith)

end PlanarArxiv.Construction
