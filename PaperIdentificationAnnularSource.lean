import PaperIdentificationTailEnvelope
import PaperIdentificationRadialPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def annularTailDifference (R S:ℝ) (f g:Plane→ℝ) : Plane→ℝ :=
  fun z=>(ball (0:Plane) S\ball 0 R).indicator f z-(ball (0:Plane) R)ᶜ.indicator g z

theorem annularTailDifference_zero (R S:ℝ) (f g:Plane→ℝ) {z:Plane} (hz:‖z‖ < R) :
    annularTailDifference R S f g z=0 := by
  have hR : z∈ball (0:Plane) R := mem_ball_zero_iff.mpr hz
  simp only [annularTailDifference,indicator_of_notMem (show z∉ball (0:Plane) S\ball 0 R from fun h=>h.2 hR),
    indicator_of_notMem (show z∉(ball (0:Plane) R)ᶜ from fun h=>h hR),sub_self]

theorem annularTailDifference_envelope {R S C B m:ℝ} (hC:0 ≤ C) (hB:0 ≤ B)
    {f g:Plane→ℝ} (hf:∀z∈ball (0:Plane) S,|f z| ≤ C*(1+‖z‖)^(-m))
    (hg:∀z,|g z| ≤ B*(1+‖z‖)^(-m)) :
    ∀z,|annularTailDifference R S f g z| ≤ (C+B)*(1+‖z‖)^(-m) := by
  intro z
  have ha : |(ball (0:Plane) S\ball 0 R).indicator f z| ≤ C*(1+‖z‖)^(-m) := by
    by_cases hz:z∈ball (0:Plane) S\ball 0 R
    · simpa only [indicator_of_mem hz] using hf z hz.1
    · rw [indicator_of_notMem hz,abs_zero]; positivity
  have hb : |(ball (0:Plane) R)ᶜ.indicator g z| ≤ B*(1+‖z‖)^(-m) := by
    by_cases hz:z∈(ball (0:Plane) R)ᶜ
    · simpa only [indicator_of_mem hz] using hg z
    · rw [indicator_of_notMem hz,abs_zero]; positivity
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem annularTailDifference_aestronglyMeasurable {R S:ℝ} {f g:Plane→ℝ}
    (hf:AEStronglyMeasurable f (volume.restrict (ball (0:Plane) S)))
    (hg:AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (annularTailDifference R S f g) volume := by
  have ha : AEStronglyMeasurable ((ball (0:Plane) S\ball 0 R).indicator f) volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_ball.diff measurableSet_ball)).mpr
      (hf.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
  exact ha.sub (hg.indicator measurableSet_ball.compl)

/-- The actual annulus and the finite radial exterior are estimated
together. Both are genuine sources and use one physical truncation radius. -/
theorem annular_radial_tail_potential_small {m γ r:ℝ} (hγ:0 ≤ γ)
    (hm:2 < m-γ) (hr:0 < r) :
    ∃K>0,∀δ C B:ℝ,0<δ→δ≤2*r→0≤C→0≤B→∀f g:Plane→ℝ,
      AEStronglyMeasurable f (volume.restrict (ball (0:Plane) (4*r/δ)))→
      AEStronglyMeasurable g volume→
      (∀z∈ball (0:Plane) (4*r/δ),|f z|≤C*(1+‖z‖)^(-m))→
      (∀z,|g z|≤B*(1+‖z‖)^(-m))→
      let T:=annularTailDifference (2*r/δ) (4*r/δ) f g
      Integrable T ∧ Integrable (fun z=>(1+|Real.log ‖z‖|)*|T z|) ∧
      (∫z,(1+|Real.log ‖z‖|)*|T z|) ≤ K*(C+B)*δ^γ ∧
      (∀y,|bridgePotential T y| ≤ K*(C+B)*δ^γ*ell y) ∧
      ‖bridgeGradient T‖ ≤ K*(C+B)*δ^γ := by
  obtain ⟨K,hK,hbound⟩ := centered_physical_tail_small (r:=2*r) hγ hm (by positivity)
  refine ⟨K,hK,?_⟩
  intro δ C B hδ hδr hC hB f g hf hg hfe hge
  exact hbound δ (C+B) hδ hδr (by positivity) _
    (annularTailDifference_aestronglyMeasurable hf hg)
    (fun z hz=>annularTailDifference_zero _ _ _ _ hz)
    (annularTailDifference_envelope hC hB hfe hge)

end PlanarArxiv.Multicore
