import ReducedCircleStability
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace RadialPower.ReducedEquations

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normal is fixed after parametrizing the moving circle. The true
first variation of the cross stress differentiates only its two fields. -/
def crossStressFirstVariation (a b da db n : E) : E :=
  crossStress da b n+crossStress a db n

theorem crossStress_hasDerivAt {a b : ℝ → E} {da db : E} {t : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (n : E) :
    HasDerivAt (fun s => crossStress (a s) (b s) n)
      (crossStressFirstVariation (a t) (b t) da db n) t := by
  have hn : HasDerivAt (fun _ : ℝ => n) 0 t := hasDerivAt_const t n
  have h := (((hb.inner ℝ hn).smul ha).add ((ha.inner ℝ hn).smul hb)).sub
    ((ha.inner ℝ hb).smul hn)
  convert h using 1
  · rfl
  · simp only [crossStressFirstVariation,crossStress,inner_zero_right,
      smul_zero,zero_add,add_smul]
    module

/-- Stability of the true first variation, before inserting any bounds
on actual fields or their parameter derivatives. -/
theorem crossStressFirstVariation_difference_norm_le (a b da db a₀ b₀ da₀ db₀ n : E) :
    ‖crossStressFirstVariation a b da db n-crossStressFirstVariation a₀ b₀ da₀ db₀ n‖ ≤
      3*(‖da-da₀‖*‖b‖+‖da₀‖*‖b-b₀‖+‖a-a₀‖*‖db‖+‖a₀‖*‖db-db₀‖)*‖n‖ := by
  have he : crossStressFirstVariation a b da db n-crossStressFirstVariation a₀ b₀ da₀ db₀ n =
      (crossStress da b n-crossStress da₀ b₀ n)+(crossStress a db n-crossStress a₀ db₀ n) := by
    unfold crossStressFirstVariation
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add
    (crossStress_difference_norm_le da b da₀ b₀ n)
    (crossStress_difference_norm_le a db a₀ db₀ n)).trans_eq (by ring))

theorem crossStressFirstVariation_difference_le {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {a b da db a₀ b₀ da₀ db₀ n : E} (hn : ‖n‖=1)
    (ha : ‖a-a₀‖ ≤ δ) (hb : ‖b-b₀‖ ≤ δ)
    (hda : ‖da-da₀‖ ≤ δ) (hdb : ‖db-db₀‖ ≤ δ)
    (hbM : ‖b‖ ≤ M) (hdaM : ‖da₀‖ ≤ M) (hdbM : ‖db‖ ≤ M) (haM : ‖a₀‖ ≤ M) :
    ‖crossStressFirstVariation a b da db n-crossStressFirstVariation a₀ b₀ da₀ db₀ n‖ ≤ 12*M*δ := by
  have hh := crossStressFirstVariation_difference_norm_le a b da db a₀ b₀ da₀ db₀ n
  rw [hn,mul_one] at hh
  have h1 := mul_le_mul hda hbM (norm_nonneg _) hδ
  have h2 := mul_le_mul hdaM hb (norm_nonneg _) hM
  have h3 := mul_le_mul ha hdbM (norm_nonneg _) hδ
  have h4 := mul_le_mul haM hdb (norm_nonneg _) hM
  nlinarith

end InnerProduct

local notation "E" => EuclideanSpace ℝ (Fin 2)

def circleStressFirstVariation (R : ℝ) (A B DA DB : ℝ → E) : E :=
  R • ∫ θ in -Real.pi..Real.pi,crossStressFirstVariation (A θ) (B θ) (DA θ) (DB θ) (circleNormal θ)

/-- The derivative error is estimated from the actual field and mixed-jet
errors. No bound on the derivative of the stress integral is assumed. -/
theorem circleStressFirstVariation_difference_le {R M δ : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {A B DA DB A₀ B₀ DA₀ DB₀ : ℝ → E}
    (hA : Continuous A) (hB : Continuous B) (hDA : Continuous DA) (hDB : Continuous DB)
    (hA₀ : Continuous A₀) (hB₀ : Continuous B₀) (hDA₀ : Continuous DA₀) (hDB₀ : Continuous DB₀)
    (heA : ∀ θ,‖A θ-A₀ θ‖ ≤ δ) (heB : ∀ θ,‖B θ-B₀ θ‖ ≤ δ)
    (heDA : ∀ θ,‖DA θ-DA₀ θ‖ ≤ δ) (heDB : ∀ θ,‖DB θ-DB₀ θ‖ ≤ δ)
    (hbM : ∀ θ,‖B θ‖ ≤ M) (hdaM : ∀ θ,‖DA₀ θ‖ ≤ M)
    (hdbM : ∀ θ,‖DB θ‖ ≤ M) (haM : ∀ θ,‖A₀ θ‖ ≤ M) :
    ‖circleStressFirstVariation R A B DA DB-circleStressFirstVariation R A₀ B₀ DA₀ DB₀‖ ≤
      24*Real.pi*R*M*δ := by
  have hp (θ : ℝ) := crossStressFirstVariation_difference_le hM hδ (circleNormal_norm θ)
    (heA θ) (heB θ) (heDA θ) (heDB θ) (hbM θ) (hdaM θ) (hdbM θ) (haM θ)
  have hc : Continuous (fun θ => crossStressFirstVariation (A θ) (B θ) (DA θ) (DB θ) (circleNormal θ)) :=
    (crossStress_continuous hDA hB circleNormal_continuous).add
      (crossStress_continuous hA hDB circleNormal_continuous)
  have hc₀ : Continuous (fun θ => crossStressFirstVariation (A₀ θ) (B₀ θ) (DA₀ θ) (DB₀ θ) (circleNormal θ)) :=
    (crossStress_continuous hDA₀ hB₀ circleNormal_continuous).add
      (crossStress_continuous hA₀ hDB₀ circleNormal_continuous)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -Real.pi) (b := Real.pi) (fun θ _ => hp θ)
  have hlen : |Real.pi- -Real.pi|=2*Real.pi := by
    rw [abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi- -Real.pi)]
    ring
  rw [hlen] at hi
  unfold circleStressFirstVariation
  rw [← smul_sub,← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc₀.intervalIntegrable _ _),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
  exact (mul_le_mul_of_nonneg_left hi hR).trans_eq (by ring)

end RadialPower.ReducedEquations
