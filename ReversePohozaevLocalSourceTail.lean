import ReversePohozaevGradientNearLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem whole_integral_translate (f : E→ℝ) (c : E) :
    (∫y,f (c+y))=∫y,f y := by
  exact (measurePreserving_add_left volume c).integral_comp
    (MeasurableEquiv.addLeft c).measurableEmbedding f

theorem integrable_translate {f : E→ℝ} (hf : Integrable f) (c : E) :
    Integrable (fun y=>f (c+y)) :=
  (measurePreserving_add_left volume c).integrable_comp_of_integrable hf

theorem ball_integral_translate (f : E→ℝ) (c : E) (R : ℝ) :
    (∫y in ball (0:E) R,f (c+y))=∫y in ball c R,f y := by
  have h := (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft c).measurableEmbedding f (ball c R)
  have he : (fun y:E=>c+y)⁻¹' ball c R=ball 0 R := by
    ext y
    simp only [mem_preimage,mem_ball,dist_eq_norm,sub_zero,add_sub_cancel_left]
  rwa [he] at h

/-- A fixed local source mass tends uniformly to zero as its center
escapes to infinity, using only actual nonnegative finite total mass. -/
theorem local_source_mass_small_at_infinity {f : E→ℝ} (hf : Continuous f)
    (hi : Integrable f) (hn : ∀y,0≤f y) (R : ℝ)
    {η : ℝ} (hη : 0<η) :
    ∃L:ℝ,0<L ∧ ∀c:E,L≤‖c‖→(∫y in ball (0:E) R,f (c+y))≤η := by
  have he := NormedAddGroup.tendsto_nhds_zero.mp
    (newton_moving_ball_mass_tendsto hf hi hn) η hη
  rw [←Metric.cobounded_eq_cocompact] at he
  obtain ⟨T,-,hT⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp he
  let L := max (max T (2*R)) 1
  refine ⟨L,lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _),?_⟩
  intro c hc
  have hTc : T≤‖c‖ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hc
  have hRc : R≤‖c‖/2 := by
    have hh : 2*R≤‖c‖ := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hc
    linarith
  rw [ball_integral_translate]
  have hle : (∫y in ball c R,f y)≤∫y in ball c (‖c‖/2),f y := by
    apply setIntegral_mono_set hi.integrableOn
    · exact ae_of_all _ hn
    · exact Eventually.of_forall fun y hy => (ball_subset_ball hRc) hy
  exact hle.trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hT hTc).le))

end RadialPower.ReversePohozaev
