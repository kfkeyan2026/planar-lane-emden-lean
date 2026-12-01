import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.ReducedC1

variable {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]

/-- The genuine sum of the value and derivative suprema. Inserting zero
handles the empty compact set without a nonemptiness convention. -/
def configurationC1Error (K : Set X) (F G : X → ι → Y) : ℝ :=
  sSup (insert 0 ((fun x => ‖F x-G x‖) '' K)) +
    sSup (insert 0 ((fun x => ‖fderiv ℝ F x-fderiv ℝ G x‖) '' K))

/-- Finite coordinate derivatives assemble into the actual Frechet derivative;
the target configuration space carries its native supremum norm. -/
theorem configuration_first_jet_bound {F G : X → ι → Y} {x : X} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ j, DifferentiableAt ℝ (fun y => F y j) x)
    (hG : ∀ j, DifferentiableAt ℝ (fun y => G y j) x)
    (hv : ∀ j, ‖F x j-G x j‖ ≤ A)
    (hd : ∀ j, ‖fderiv ℝ (fun y => F y j) x-
      fderiv ℝ (fun y => G y j) x‖ ≤ B) :
    DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ G x ∧
      ‖F x-G x‖ ≤ A ∧ ‖fderiv ℝ F x-fderiv ℝ G x‖ ≤ B := by
  have hDF := hasFDerivAt_pi.mpr (fun j => (hF j).hasFDerivAt)
  have hDG := hasFDerivAt_pi.mpr (fun j => (hG j).hasFDerivAt)
  refine ⟨hDF.differentiableAt,hDG.differentiableAt,
    (pi_norm_le_iff_of_nonneg hA).mpr hv,?_⟩
  rw [hDF.fderiv,hDG.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg v))).mpr
  intro j
  exact ((fderiv ℝ (fun y => F y j) x-fderiv ℝ (fun y => G y j) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hd j) (norm_nonneg v))

/-- Uniform pointwise estimates first establish both bounded supremum sets,
then control the full sum of suprema. -/
theorem configurationC1Error_bound {K : Set X} {F G : X → ι → Y} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : ∀ x∈K, ‖F x-G x‖ ≤ A)
    (hd : ∀ x∈K, ‖fderiv ℝ F x-fderiv ℝ G x‖ ≤ B) :
    BddAbove (insert 0 ((fun x => ‖F x-G x‖) '' K)) ∧
      BddAbove (insert 0 ((fun x => ‖fderiv ℝ F x-fderiv ℝ G x‖) '' K)) ∧
      0 ≤ configurationC1Error K F G ∧ configurationC1Error K F G ≤ A+B := by
  have hva : ∀ r∈insert 0 ((fun x => ‖F x-G x‖) '' K), r ≤ A := by
    intro r hr
    rcases hr with rfl | ⟨x,hx,rfl⟩
    · exact hA
    · exact hv x hx
  have hda : ∀ r∈insert 0 ((fun x => ‖fderiv ℝ F x-fderiv ℝ G x‖) '' K), r ≤ B := by
    intro r hr
    rcases hr with rfl | ⟨x,hx,rfl⟩
    · exact hB
    · exact hd x hx
  have hvb : BddAbove (insert 0 ((fun x => ‖F x-G x‖) '' K)) := ⟨A,hva⟩
  have hdb : BddAbove (insert 0 ((fun x => ‖fderiv ℝ F x-fderiv ℝ G x‖) '' K)) := ⟨B,hda⟩
  refine ⟨hvb,hdb,add_nonneg (le_csSup hvb (mem_insert 0 _))
    (le_csSup hdb (mem_insert 0 _)),?_⟩
  exact add_le_add (csSup_le ⟨0,mem_insert 0 _⟩ hva)
    (csSup_le ⟨0,mem_insert 0 _⟩ hda)

theorem configurationC1Error_bound_of_components {K : Set X} {F G : X → ι → Y}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ x∈K, ∀ j, DifferentiableAt ℝ (fun y => F y j) x)
    (hG : ∀ x∈K, ∀ j, DifferentiableAt ℝ (fun y => G y j) x)
    (hv : ∀ x∈K, ∀ j, ‖F x j-G x j‖ ≤ A)
    (hd : ∀ x∈K, ∀ j, ‖fderiv ℝ (fun y => F y j) x-
      fderiv ℝ (fun y => G y j) x‖ ≤ B) :
    configurationC1Error K F G ≤ A+B := by
  have h x hx := configuration_first_jet_bound hA hB (hF x hx) (hG x hx)
    (hv x hx) (hd x hx)
  exact (configurationC1Error_bound hA hB (fun x hx => (h x hx).2.2.1)
    (fun x hx => (h x hx).2.2.2)).2.2.2

/-- Normalization applies identically to a vector and to a genuine bounded
linear derivative. -/
theorem normalized_vector_error {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a B : ℝ} (ha : 0 < a) {v w : V}
    (h : ‖v-a • w‖ ≤ B) : ‖a⁻¹ • v-w‖ ≤ B/a := by
  have he : a⁻¹ • v-w = a⁻¹ • (v-a • w) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  calc
    _ ≤ a⁻¹*B := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)
    _ = B/a := by ring

/-- Per-center unnormalized force and derivative errors imply the complete
normalized configuration C1 estimate, with no assumption on an already
assembled vector derivative. -/
theorem normalized_configurationC1Error_bound {K : Set X} {F G : X → ι → Y}
    {c a A B : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ x∈K, ∀ j, DifferentiableAt ℝ (fun y => F y j) x)
    (hG : ∀ x∈K, ∀ j, DifferentiableAt ℝ (fun y => G y j) x)
    (hv : ∀ x∈K, ∀ j, ‖c • F x j-a • G x j‖ ≤ A)
    (hd : ∀ x∈K, ∀ j, ‖c • fderiv ℝ (fun y => F y j) x-
      a • fderiv ℝ (fun y => G y j) x‖ ≤ B) :
    configurationC1Error K (fun x j => a⁻¹ • (c • F x j)) G ≤ (A+B)/a := by
  have hnF (x : X) (hx : x∈K) (j : ι) :
      HasFDerivAt (fun y => a⁻¹ • (c • F y j))
        (a⁻¹ • (c • fderiv ℝ (fun y => F y j) x)) x :=
    ((hF x hx j).hasFDerivAt.const_smul c).const_smul a⁻¹
  have hdn (x : X) (hx : x∈K) (j : ι) :
      ‖fderiv ℝ (fun y => a⁻¹ • (c • F y j)) x-
        fderiv ℝ (fun y => G y j) x‖ ≤ B/a := by
    rw [(hnF x hx j).fderiv]
    exact normalized_vector_error ha (hd x hx j)
  have hh := configurationC1Error_bound_of_components
    (F := fun x j => a⁻¹ • (c • F x j))
    (div_nonneg hA ha.le) (div_nonneg hB ha.le)
    (fun x hx j => (hnF x hx j).differentiableAt) hG
    (fun x hx j => normalized_vector_error ha (hv x hx j))
    hdn
  simpa only [add_div] using hh

end RadialPower.ReducedC1
