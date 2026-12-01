import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Exact scalar height-law assertion from planar_LE_20261011.tex, lines 594-601
and Proposition 6.12: for every L >= 0, H/e - log H = L has a unique solution
H >= e. This does not assert that PDE maxima converge to that solution.
-/

namespace PlanarEndpoint
open Set

noncomputable def normalizedHeightLaw (t : ℝ) : ℝ := t - 1 - Real.log t
noncomputable def heightLaw (H : ℝ) : ℝ := H / Real.exp 1 - Real.log H

theorem normalizedHeightLaw_strictMono : StrictMonoOn normalizedHeightLaw (Ici 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_trans ha0 hab
  have hratio : 1 < b / a := (one_lt_div ha0).2 hab
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hb0 ha0) (ne_of_gt hratio)
  rw [Real.log_div (ne_of_gt hb0) (ne_of_gt ha0)] at hlog
  have hrat_le : b / a - 1 ≤ b - a := by
    have hm : 0 ≤ (a - 1) * (b - a) := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hab.le)
    have heq : b / a - 1 = (b - a) / a := by field_simp
    rw [heq]
    apply (div_le_iff₀ ha0).2
    nlinarith
  unfold normalizedHeightLaw
  linarith

theorem normalizedHeightLaw_exists (L : ℝ) (hL : 0 ≤ L) :
    ∃ t, 1 ≤ t ∧ normalizedHeightLaw t = L := by
  let b : ℝ := (L + 2) ^ 2
  have hbase : 0 < L + 2 := by linarith
  have hb : 1 ≤ b := by dsimp [b]; nlinarith [sq_nonneg L]
  have hlog : Real.log (L + 2) ≤ L + 1 := by
    linarith [Real.log_le_sub_one_of_pos hbase]
  have hbound : L ≤ normalizedHeightLaw b := by
    unfold normalizedHeightLaw
    dsimp [b]
    rw [Real.log_pow]
    norm_num
    nlinarith [sq_nonneg L]
  have hc : ContinuousOn normalizedHeightLaw (Icc 1 b) := by
    unfold normalizedHeightLaw
    exact (continuousOn_id.sub continuousOn_const).sub
      (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  have hz : normalizedHeightLaw 1 = 0 := by simp [normalizedHeightLaw]
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hb hc ⟨by simpa [hz] using hL, hbound⟩
  exact ⟨t, ht.1, heq⟩

theorem heightLaw_exp_mul {t : ℝ} (ht : 0 < t) :
    heightLaw (Real.exp 1 * t) = normalizedHeightLaw t := by
  unfold heightLaw normalizedHeightLaw
  rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt ht), Real.log_exp]
  have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
  field_simp
  ring

theorem endpoint_height_exists_unique (L : ℝ) (hL : 0 ≤ L) :
    ∃! H : ℝ, Real.exp 1 ≤ H ∧ heightLaw H = L := by
  obtain ⟨t, ht, heq⟩ := normalizedHeightLaw_exists L hL
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨Real.exp 1 * t, ⟨?_, ?_⟩, ?_⟩
  · nlinarith
  · rw [heightLaw_exp_mul ht0, heq]
  · intro H hH
    have hr : 1 ≤ H / Real.exp 1 := (one_le_div he0).2 hH.1
    have hr0 : 0 < H / Real.exp 1 := lt_of_lt_of_le zero_lt_one hr
    have hrmul : Real.exp 1 * (H / Real.exp 1) = H := by field_simp
    have hnorm : normalizedHeightLaw (H / Real.exp 1) = L := by
      rw [← heightLaw_exp_mul hr0, hrmul, hH.2]
    have heqt : H / Real.exp 1 = t :=
      normalizedHeightLaw_strictMono.injOn hr ht (hnorm.trans heq.symm)
    rw [← hrmul, heqt]

end PlanarEndpoint

#print axioms PlanarEndpoint.normalizedHeightLaw_strictMono
#print axioms PlanarEndpoint.normalizedHeightLaw_exists
#print axioms PlanarEndpoint.heightLaw_exp_mul
#print axioms PlanarEndpoint.endpoint_height_exists_unique
