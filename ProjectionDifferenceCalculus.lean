import ProjectionWeakDifferenceEnergy
import ProjectionDifferencePairing
import DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace RadialPower.ProjectionBoundaryRegularity

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def fieldDifference {F : Type*} [AddCommGroup F] [Module ℝ F]
    (a : E) (h : ℝ) (G : E → F) (x : E) : F := h⁻¹ • (G (x + a) - G x)

theorem fieldDifference_memLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {a : E} (hΩa : ∀ x : E, x+a∈Ω ↔ x∈Ω)
    {G : E → F} (hG : MemLp G 2 (volume.restrict Ω)) (h : ℝ) :
    MemLp (fieldDifference a h G) 2 (volume.restrict Ω) := by
  exact ((hG.comp_measurePreserving (translation_preserves_restricted_volume hΩa)).sub hG).const_smul h⁻¹

/-- An explicit true weak-gradient witness for the actual difference quotient. -/
def differenceWitness [NeZero d] {Ω : Set E} {a : E}
    (hΩa : ∀ x : E, x+a∈Ω ↔ x∈Ω) {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (h : ℝ) :
    DeGiorgi.MemW1pWitness 2 (fieldDifference a h u) Ω where
  memLp := fieldDifference_memLp hΩa w.memLp h
  weakGrad := fieldDifference a h w.weakGrad
  weakGrad_component_memLp i := by
    convert! fieldDifference_memLp hΩa (w.weakGrad_component_memLp i) h using 1
  isWeakGrad i := by
    have ht := (((translatedWitness hΩa w).add (w.smul (-1))).smul h⁻¹).isWeakGrad i
    convert! ht using 1
    · funext x
      simp [fieldDifference, translatedWitness, DeGiorgi.MemW1pWitness.add,
        DeGiorgi.MemW1pWitness.smul, sub_eq_add_neg]
    · funext x
      simp [fieldDifference, sub_eq_add_neg]

theorem fieldDifference_memH01 [NeZero d] {Ω : Set E} {a : E}
    (hΩa : ∀ x : E, x+a∈Ω ↔ x∈Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemH01 u Ω) (h : ℝ) : DeGiorgi.MemH01 (fieldDifference a h u) Ω := by
  change DeGiorgi.MemH01 (fun x => h⁻¹ * (u (x + a) - u x)) Ω
  simpa only [div_eq_mul_inv, mul_comm] using memW01p_difference_quotient hΩa hu h

def l2Size {F : Type*} [NormedAddCommGroup F] (Ω : Set E) (G : E → F) : ℝ :=
  (eLpNorm G 2 (volume.restrict Ω)).toReal

theorem l2Size_nonneg {F : Type*} [NormedAddCommGroup F] (Ω : Set E) (G : E → F) :
    0 ≤ l2Size Ω G := ENNReal.toReal_nonneg

theorem l2Size_le_mul {F H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup H]
    {Ω : Set E} {f : E → F} {g : E → H}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    {C : ℝ} (hb : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ C*‖g x‖) :
    l2Size Ω f ≤ C*l2Size Ω g := by
  rw [l2Size, l2Size, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hb] with x hfx hgx hx
  simpa only [hfx,hgx] using hx

theorem integral_inner_eq_L2 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ω : Set E} {f g : E → F}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    (∫ x in Ω, ⟪f x,g x⟫_ℝ) = ⟪hf.toLp f,hg.toLp g⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [hx,hy]

theorem inner_integrable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ω : Set E} {f g : E → F}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => ⟪f x,g x⟫_ℝ) Ω := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [hx,hy]

theorem abs_integral_inner_le_l2Size {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {Ω : Set E} {f g : E → F}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    |∫ x in Ω, ⟪f x,g x⟫_ℝ| ≤ l2Size Ω f*l2Size Ω g := by
  rw [integral_inner_eq_L2 hf hg, l2Size, l2Size, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

theorem integral_norm_sq_eq_l2Size_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {Ω : Set E} {f : E → F}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    (∫ x in Ω, ‖f x‖^2) = (l2Size Ω f)^2 := by
  simpa only [real_inner_self_eq_norm_sq, Lp.norm_toLp, l2Size] using integral_inner_eq_L2 hf hf

theorem fieldDifference_inner_pairing {Ω : Set E} {a : E}
    (hΩa : ∀ x : E, x+a∈Ω ↔ x∈Ω) {f g : E → E}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) (h : ℝ) :
    (∫ x in Ω, ⟪fieldDifference a h f x,g x⟫_ℝ) =
      -(∫ x in Ω, ⟪f x,fieldDifference (-a) (-h) g x⟫_ℝ) := by
  have hfi (i : Fin d) := hf.eval_piLp i
  have hgi (i : Fin d) := hg.eval_piLp i
  have heq (i : Fin d) := difference_quotient_pairing hΩa (hfi i) (hgi i) h
  have hiL (i : Fin d) : IntegrableOn
      (fun x => fieldDifference a h f x i * g x i) Ω := by
    simpa only [fieldDifference, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using (heq i).1
  have hiR (i : Fin d) : IntegrableOn
      (fun x => f x i * fieldDifference (-a) (-h) g x i) Ω := by
    simpa only [fieldDifference, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
      div_eq_mul_inv, sub_eq_add_neg, mul_comm] using (heq i).2.1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [mul_comm (g _ _), mul_comm (fieldDifference (-a) (-h) g _ _)]
  rw [integral_finsetSum _ (fun i _ => hiL i), integral_finsetSum _ (fun i _ => hiR i),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa [fieldDifference, div_eq_mul_inv, mul_comm, sub_eq_add_neg, mul_add] using (heq i).2.2

end RadialPower.ProjectionBoundaryRegularity
