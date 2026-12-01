import NecessaryExtendedTightness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.LocalDefects.PositiveLocalSequence
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual nonnegative truncated sources make the annular integral
antitone in its inner radius. -/
theorem ordinary_tail_antitone {D : PlanarPDE.Domain} (s : PositiveLocalSequence D) (n : ℕ) :
    Antitone (fun K : ℝ => ∫ x in {x : Plane | K<‖x‖ ∧ ‖x‖<s.radius n},s.f n x+s.g n x) := by
  have hi := (s.truncated_sources_integrable n).1.add (s.truncated_sources_integrable n).2
  have hn (x : Plane) : 0 ≤ s.sourceU n x+s.sourceV n x :=
    add_nonneg ((s.truncated_sources_nonneg n).1 x) ((s.truncated_sources_nonneg n).2 x)
  have hid (K : ℝ) : (∫ x in {x : Plane | K<‖x‖ ∧ ‖x‖<s.radius n},s.f n x+s.g n x)=
      ∫ x in (closedBall (0:Plane) K)ᶜ,s.sourceU n x+s.sourceV n x := by
    have hsub : {x : Plane | K<‖x‖ ∧ ‖x‖<s.radius n}⊆ball (0:Plane) (s.radius n) :=
      fun x hx=>by simpa only [mem_ball,dist_zero_right] using hx.2
    obtain ⟨hf,_hlf,hg,_hlg,_hu,_hv⟩ := s.local_integrals_finite n
    rw [integral_add (hf.mono_set hsub) (hg.mono_set hsub),
      integral_add (s.truncated_sources_integrable n).1.integrableOn
        (s.truncated_sources_integrable n).2.integrableOn,
      (s.source_tail_integrals n K).1,(s.source_tail_integrals n K).2]
  intro K R hKR
  dsimp only
  rw [hid K,hid R]
  apply setIntegral_mono_set hi.integrableOn (Eventually.of_forall hn)
  exact Eventually.of_forall (compl_subset_compl.mpr (closedBall_subset_closedBall hKR))

/-- The epsilon form of genuine source tightness implies the manuscript
extended-real limsup formulation; no default real limsup is used. -/
theorem extended_tightness_of_ordinary {D : PlanarPDE.Domain} (s : PositiveLocalSequence D)
    (ht : s.OrdinaryTightness) : s.ExtendedOrdinaryTightness := by
  let F : ℝ → ℝ≥0∞ := fun K => Filter.limsup (fun n=>ENNReal.ofReal
    (∫ x in {x : Plane | K<‖x‖ ∧ ‖x‖<s.radius n},s.f n x+s.g n x)) atTop
  have hanti : Antitone F := by
    intro K R hKR
    apply limsup_le_limsup
    · exact Eventually.of_forall fun n=>ENNReal.ofReal_le_ofReal (s.ordinary_tail_antitone n hKR)
    all_goals isBoundedDefault
  change Tendsto F atTop (𝓝 0)
  apply (ENNReal.tendsto_atTop_zero_iff_le_of_antitone hanti).mpr
  intro ε hε
  by_cases htop : ε=⊤
  · exact ⟨0,by rw [htop]; exact le_top⟩
  have he : 0<ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨K,_hK,hbound⟩ := ht ε.toReal he
  refine ⟨K,?_⟩
  have hh : F K≤ENNReal.ofReal ε.toReal := limsup_le_of_le (by isBoundedDefault)
    (hbound.mono fun _ hn=>ENNReal.ofReal_le_ofReal hn)
  simpa only [ENNReal.ofReal_toReal htop] using hh

end RadialPower.LocalDefects.PositiveLocalSequence
