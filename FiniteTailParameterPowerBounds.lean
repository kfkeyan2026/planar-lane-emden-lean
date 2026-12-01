import FiniteTailParameterIntegrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {H E : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- True parameter derivatives commute with both radial tail kernels and
have a common quantitative operator-norm bound. The constant depends only
on m, before the smoothness order, source, parameter domain and radius. -/
theorem parameter_tail_power_jets {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ D : ℝ, 0 ≤ D →
    ∀ s : Set H, IsOpen s → Convex ℝ s → ∀ F : H → ℝ → E,
    (∀ t ≥ 1, ContDiffOn ℝ (N+1) (fun x => F x t) s) →
    (∀ n ≤ N, ∀ x ∈ s, ∀ v,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => F y t) x v) (Ici 1)) →
    (∀ n ≤ N+1, ∀ t ≥ 1, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => F y t) x‖ ≤ D*t^(-m)) →
    ∀ r ≥ 1, ∀ w : ℝ → ℝ,
    (w=(fun t => t*Real.log (t/r)) ∨ w=(fun t => t)) →
    ContDiffOn ℝ N (fun y => ∫ t in Ioi r, w t • F y t) s ∧
    ∀ n ≤ N, ∀ x ∈ s,
      (∀ v, IntegrableOn (fun t => w t • iteratedFDeriv ℝ n (fun y => F y t) x v) (Ioi r) ∧
        iteratedFDeriv ℝ n (fun y => ∫ t in Ioi r, w t • F y t) x v =
          ∫ t in Ioi r, w t • iteratedFDeriv ℝ n (fun y => F y t) x v) ∧
      ‖iteratedFDeriv ℝ n (fun y => ∫ t in Ioi r, w t • F y t) x‖ ≤
        C*D*r^(2-m) := by
  obtain ⟨C,hC,hbound⟩ := RadialShooting.tail_banach_power_bounds (E := ℝ) hm
  refine ⟨C,hC,?_⟩
  intro N D hD s hs hc F hF hM hb r hr w hw
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ht1 : ∀ t ∈ Ioi r, 1 ≤ t := fun t ht => hr.trans ht.le
  have hGcont : ContinuousOn (fun t : ℝ => D*t^(-m)) (Ioi r) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (hr0.trans ht).ne'))
  have hG : ∀ t ∈ Ioi r, 0 ≤ D*t^(-m) :=
    fun t ht => mul_nonneg hD (Real.rpow_nonneg (hr0.trans ht).le _)
  obtain ⟨hil,him,hbl,hbm⟩ := hbound D hD (fun t => D*t^(-m)) r hr
    (hGcont.aestronglyMeasurable measurableSet_Ioi)
    (fun t ht => by rw [Real.norm_eq_abs,abs_of_nonneg (hG t ht)])
  have hweights : ContinuousOn w (Ioi r) ∧ (∀ t ∈ Ioi r, 0 ≤ w t) ∧
      IntegrableOn (fun t => w t • (D*t^(-m))) (Ioi r) ∧
      ‖∫ t in Ioi r, w t • (D*t^(-m))‖ ≤ C*D*r^(2-m) := by
    rcases hw with rfl | rfl
    · refine ⟨continuousOn_id.mul ((continuousOn_id.div_const r).log ?_),?_,hil,hbl⟩
      · intro t ht
        exact ne_of_gt (div_pos (hr0.trans ht) hr0)
      · intro t ht
        exact mul_nonneg (hr0.trans ht).le
          (Real.log_nonneg ((one_le_div hr0).mpr ht.le))
    · exact ⟨continuousOn_id,fun t ht => (hr0.trans ht).le,him,hbm⟩
  have he : (fun t => |w t| *(D*t^(-m))) =ᵐ[volume.restrict (Ioi r)]
      (fun t => w t • (D*t^(-m))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [abs_of_nonneg (hweights.2.1 t ht),smul_eq_mul]
  have hi : IntegrableOn (fun t => |w t| *(D*t^(-m))) (Ioi r) :=
    hweights.2.2.1.congr he.symm
  have hmajor : (∫ t in Ioi r, |w t| *(D*t^(-m))) ≤ C*D*r^(2-m) := by
    rw [integral_congr_ae he]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hweights.2.2.2)
  have hh := weighted_parameter_integral_jets_on N hs hc measurableSet_Ioi
    F w (fun t => D*t^(-m))
    (fun t ht => hF t (ht1 t ht))
    (fun n hn x hx v => (hM n hn x hx v).mono ht1)
    hweights.1 hG hi (fun n hn t ht x hx => hb n hn t (ht1 t ht) x hx)
  refine ⟨hh.1,?_⟩
  intro n hn x hx
  exact ⟨(hh.2 n hn x hx).1,((hh.2 n hn x hx).2).trans hmajor⟩

end RadialPower

#print axioms RadialPower.parameter_tail_power_jets
