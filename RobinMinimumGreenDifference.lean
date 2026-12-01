import TransportGreenPoleRepresentative
import ReducedCanonicalGreenSymmetry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarPDE.RobinMinimum
open RadialPower.MatchingGreen RadialPower.ReducedEquations
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem moved_point_and_image_in_support {X : Type*} {L : Set X} {φ : X → X}
    (hinj : Function.Injective φ) (hid : ∀x,x∉L → φ x=x)
    {x : X} (hx : φ x≠x) : x∈L ∧ φ x∈L := by
  constructor
  · by_contra hh
    exact hx (hid x hh)
  · by_contra hh
    exact hx (hinj (hid (φ x) hh))

theorem actual_regular_difference_bounded {Ω L : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    (φ : E → E) (hinj : Function.Injective φ) (hφΩ : MapsTo φ Ω Ω)
    (hid : ∀x,x∉L → φ x=x) :
    ∃C:ℝ,0 < C ∧ ∀x∈Ω,∀y∈Ω,
      |regularPartJoint hΩ hb hg (φ x,φ y)-regularPartJoint hΩ hb hg (x,y)| ≤ C := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨C,hC,hbound⟩ := regularPartMap_compact_value_derivative_bound hΩ hb hg hL hLΩ
  have hpole {x y:E} (hx:x∈Ω) (hy:y∈L) : |regularPartJoint hΩ hb hg (x,y)| ≤ C := by
    rw [regularPartJoint_eq_map hΩ hb hg (hLΩ hy) ⟨x,subset_closure hx⟩]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (hbound y hy).1
  have hfirst {x y:E} (hx:x∈L) (hy:y∈Ω) : |regularPartJoint hΩ hb hg (x,y)| ≤ C := by
    rw [actual_regularPartJoint_symmetric hΩ hb hg (hLΩ hx) hy]
    exact hpole hy hx
  refine ⟨2*C,by positivity,?_⟩
  intro x hx y hy
  by_cases hfx : φ x=x
  · by_cases hfy : φ y=y
    · simp only [hfx,hfy,sub_self,abs_zero];positivity
    · obtain ⟨hyL,hφyL⟩ := moved_point_and_image_in_support hinj hid hfy
      exact (abs_sub _ _).trans (by linarith [hpole (hφΩ hx) hφyL,hpole hx hyL])
  · obtain ⟨hxL,hφxL⟩ := moved_point_and_image_in_support hinj hid hfx
    exact (abs_sub _ _).trans (by linarith [hfirst hφxL (hφΩ hy),hfirst hxL hy])

theorem logarithmic_distance_difference_bound {K a b : ℝ}
    (hK : 1 ≤ K) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ K*b) (hba : b ≤ K*a) :
    |Real.log a-Real.log b| ≤ Real.log K := by
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have h1 := Real.log_le_log ha hab
  have h2 := Real.log_le_log hb hba
  rw [Real.log_mul hKp.ne' hb.ne'] at h1
  rw [Real.log_mul hKp.ne' ha.ne'] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem actual_green_difference_bounded {Ω L : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    (φ : E → E) (hinj : Function.Injective φ) (hφΩ : MapsTo φ Ω Ω)
    (hid : ∀x,x∉L → φ x=x)
    {K : ℝ} (hK : 1 ≤ K)
    (hupper : ∀x y,‖φ x-φ y‖ ≤ K*‖x-y‖)
    (hlower : ∀x y,‖x-y‖ ≤ K*‖φ x-φ y‖) :
    ∃C:ℝ,0 < C ∧ ∀x∈Ω,∀y∈Ω,
      |canonicalGreen hΩ hb hg (φ x,φ y)-canonicalGreen hΩ hb hg (x,y)| ≤ C := by
  obtain ⟨C,hC,hreg⟩ := actual_regular_difference_bounded hΩ hb hg hL hLΩ φ hinj hφΩ hid
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨Real.log K/(2*Real.pi)+C,by positivity,?_⟩
  intro x hx y hy
  have hlogs : |Real.log ‖φ x-φ y‖-Real.log ‖x-y‖| ≤ Real.log K := by
    by_cases hxy : x=y
    · simp only [hxy,sub_self,norm_zero,Real.log_zero,abs_zero];exact hlogK
    · exact logarithmic_distance_difference_bound hK
        (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hxy (hinj h))))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (hupper x y) (hlower x y)
  have he : canonicalGreen hΩ hb hg (φ x,φ y)-canonicalGreen hΩ hb hg (x,y) =
      -(Real.log ‖φ x-φ y‖-Real.log ‖x-y‖)/(2*Real.pi)-
        (regularPartJoint hΩ hb hg (φ x,φ y)-regularPartJoint hΩ hb hg (x,y)) := by
    simp only [canonicalGreen];ring
  rw [he]
  apply (abs_sub _ _).trans
  have hh : |-(Real.log ‖φ x-φ y‖-Real.log ‖x-y‖)/(2*Real.pi)| ≤ Real.log K/(2*Real.pi) := by
    rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact div_le_div_of_nonneg_right hlogs (by positivity)
  exact add_le_add hh (hreg x hx y hy)

theorem actual_green_difference_continuousAt_diagonal {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (φ : E → E) (hφ : Continuous φ) {a b:E} (ha:a∈Ω) (hbΩ:b∈Ω)
    (hlocal : ∀ᶠx in 𝓝 a,φ x=x+(b-a)) :
    ContinuousAt (fun z:E × E => canonicalGreen hΩ hb hg (φ z.1,φ z.2)-
      canonicalGreen hΩ hb hg z) (a,a) ∧
    canonicalGreen hΩ hb hg (φ a,φ a)-canonicalGreen hΩ hb hg (a,a) =
      canonicalRobin hΩ hb hg a-canonicalRobin hΩ hb hg b := by
  have hφa : φ a=b := by simpa only [add_sub_cancel] using hlocal.self_of_nhds
  have hregA := ((regularPartJoint_contDiffOn_one hΩ hb hg) (a,a) ⟨ha,ha⟩).continuousWithinAt.continuousAt
    ((hΩ.prod hΩ).mem_nhds ⟨ha,ha⟩)
  have hregB := ((regularPartJoint_contDiffOn_one hΩ hb hg) (b,b) ⟨hbΩ,hbΩ⟩).continuousWithinAt.continuousAt
    ((hΩ.prod hΩ).mem_nhds ⟨hbΩ,hbΩ⟩)
  have hcomp : ContinuousAt (fun z:E × E => regularPartJoint hΩ hb hg (φ z.1,φ z.2)) (a,a) := by
    have hh : ContinuousAt (regularPartJoint hΩ hb hg) (φ a,φ a) := by
      simpa only [hφa] using hregB
    exact hh.comp (x := (a,a)) (f := fun z:E × E => (φ z.1,φ z.2)) (by fun_prop)
  have he : (fun z:E × E => canonicalGreen hΩ hb hg (φ z.1,φ z.2)-canonicalGreen hΩ hb hg z)
      =ᶠ[𝓝 (a,a)] (fun z => regularPartJoint hΩ hb hg z-regularPartJoint hΩ hb hg (φ z.1,φ z.2)) := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hlocal,
      continuous_snd.continuousAt.tendsto.eventually hlocal] with z hx hy
    have hdiff : φ z.1-φ z.2=z.1-z.2 := by rw [hx,hy];abel
    simp only [canonicalGreen,hdiff];ring
  refine ⟨(hregA.sub hcomp).congr he.symm,?_⟩
  simp only [hφa,canonicalGreen,canonicalRobin,sub_self,norm_zero,Real.log_zero,
    neg_zero,zero_div,zero_sub]
  ring

end PlanarPDE.RobinMinimum
