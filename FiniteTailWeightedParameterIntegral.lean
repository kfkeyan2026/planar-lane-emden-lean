import FiniteExpansionWeakIntegralJets
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {α H E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parameter-independent scalar weights preserve genuine differentiable
integrals. Only fixed-direction source sections must be strongly measurable. -/
theorem weighted_parameter_integral_jets
    (μ : Measure α) (N : ℕ) {s : Set H} (hs : IsOpen s) (hc : Convex ℝ s)
    (F : H → α → E) (w G : α → ℝ)
    (hF : ∀ a, ContDiffOn ℝ (N+1) (fun x => F x a) s)
    (hM : ∀ n ≤ N, ∀ x ∈ s, ∀ v,
      AEStronglyMeasurable (fun a => iteratedFDeriv ℝ n (fun y => F y a) x v) μ)
    (hw : AEStronglyMeasurable w μ)
    (hG : ∀ a, 0 ≤ G a)
    (hi : Integrable (fun a => |w a| *G a) μ)
    (hb : ∀ n ≤ N+1, ∀ a, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => F y a) x‖ ≤ G a) :
    ContDiffOn ℝ N (fun y => ∫ a, w a • F y a ∂μ) s ∧
    ∀ n ≤ N, ∀ x ∈ s,
      (∀ v, Integrable (fun a => w a • iteratedFDeriv ℝ n (fun y => F y a) x v) μ ∧
        iteratedFDeriv ℝ n (fun y => ∫ a, w a • F y a ∂μ) x v =
          ∫ a, w a • iteratedFDeriv ℝ n (fun y => F y a) x v ∂μ) ∧
      ‖iteratedFDeriv ℝ n (fun y => ∫ a, w a • F y a ∂μ) x‖ ≤
        ∫ a, |w a| *G a ∂μ := by
  let K : H → α → E := fun y a => w a • F y a
  let B : α → ℝ := fun a => |w a| *G a
  have hK : ∀ a, ContDiffOn ℝ (N+1) (fun y => K y a) s :=
    fun a => (hF a).const_smul (w a)
  have hjet : ∀ n ≤ N+1, ∀ a, ∀ x ∈ s,
      iteratedFDeriv ℝ n (fun y => K y a) x =
        w a • iteratedFDeriv ℝ n (fun y => F y a) x := by
    intro n hn a x hx
    exact iteratedFDeriv_const_smul_apply'
      (((hF a).contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hn))
  have hB : ∀ n ≤ N+1, ∀ a, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => K y a) x‖ ≤ B a := by
    intro n hn a x hx
    rw [hjet n hn a x hx,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb n hn a x hx) (abs_nonneg _)
  have hA : ∀ n ≤ N, ∀ x ∈ s, ∀ v,
      Integrable (fun a => iteratedFDeriv ℝ n (fun y => K y a) x v) μ := by
    intro n hn x hx v
    have he : (fun a => iteratedFDeriv ℝ n (fun y => K y a) x v) =
        (fun a => w a • iteratedFDeriv ℝ n (fun y => F y a) x v) := by
      funext a
      rw [hjet n (hn.trans (Nat.le_succ N)) a x hx]
      rfl
    have hmeas : AEStronglyMeasurable
        (fun a => w a • iteratedFDeriv ℝ n (fun y => F y a) x v) μ :=
      hw.smul (hM n hn x hx v)
    rw [←he] at hmeas
    apply (hi.mul_const (∏ i, ‖v i‖)).mono' hmeas
    exact ae_of_all μ fun a =>
      ((iteratedFDeriv ℝ n (fun y => K y a) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hB n (hn.trans (Nat.le_succ N)) a x hx)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hbae : ∀ n ≤ N+1, ∀ᵐ a ∂μ, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => K y a) x‖ ≤ B a :=
    fun n hn => ae_of_all μ (hB n hn)
  have hEq : ∀ {n : ℕ}, n ≤ N → ∀ {x : H}, x ∈ s → ∀ v : Fin n → H,
      iteratedFDeriv ℝ n (fun y => ∫ a, K y a ∂μ) x v =
        ∫ a, iteratedFDeriv ℝ n (fun y => K y a) x v ∂μ :=
    fun {_} hn {_} hx v => iteratedFDeriv_integral_of_directional_dominated_jets
      μ N hs hc K hK hA (fun _ => B) (fun _ _ => hi) hbae hn hx v
  refine ⟨contDiffOn_integral_of_directional_dominated_jets
    μ N hs hc K hK hA (fun _ => B) (fun _ _ => hi) hbae,?_⟩
  intro n hn x hx
  have hE : ∀ v, iteratedFDeriv ℝ n (fun y => ∫ a, K y a ∂μ) x v =
      ∫ a, w a • iteratedFDeriv ℝ n (fun y => F y a) x v ∂μ := by
    intro v
    rw [hEq hn hx v]
    apply integral_congr_ae
    exact ae_of_all μ fun a => by
      dsimp only
      rw [hjet n (hn.trans (Nat.le_succ N)) a x hx]
      rfl
  refine ⟨?_,?_⟩
  · intro v
    refine ⟨?_,hE v⟩
    apply (hA n hn x hx v).congr
    exact ae_of_all μ fun a => by
      dsimp only
      rw [hjet n (hn.trans (Nat.le_succ N)) a x hx]
      rfl
  · apply ContinuousMultilinearMap.opNorm_le_bound
      (integral_nonneg fun a => mul_nonneg (abs_nonneg _) (hG a))
    intro v
    change ‖iteratedFDeriv ℝ n (fun y => ∫ a, K y a ∂μ) x v‖ ≤ _
    rw [hEq hn hx v,←integral_mul_const]
    apply norm_integral_le_of_norm_le (hi.mul_const (∏ i, ‖v i‖))
    exact ae_of_all μ fun a =>
      ((iteratedFDeriv ℝ n (fun y => K y a) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hB n (hn.trans (Nat.le_succ N)) a x hx)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end RadialPower

#print axioms RadialPower.weighted_parameter_integral_jets

