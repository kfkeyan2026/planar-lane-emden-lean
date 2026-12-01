import PaperTransportGreenRegular
import RobinMinimumGreenDifference

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric PlanarPDE PlanarPDE.NormalizedBoundary
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

def transportRegular (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) (z : E × E) : ℝ :=
  Perron.regularValue D hg z.1 z.2

def transportGreen (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) (z : E × E) : ℝ :=
  Perron.green D hg z.1 z.2

theorem transportGreen_eq_log (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) (z : E × E) :
    transportGreen D hg z = -Real.log ‖z.1-z.2‖/(2*Real.pi)-transportRegular D hg z :=
  Perron.green_eq_fundamental_sub_regularValue D hg z.1 z.2

theorem transport_regular_difference_bounded (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {L : Set E} (hL : IsCompact L) (hLΩ : L ⊆ D.region)
    (φ : E → E) (hinj : Function.Injective φ) (hφΩ : MapsTo φ D.region D.region)
    (hid : ∀ x, x ∉ L → φ x=x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D.region, ∀ y ∈ D.region,
      |transportRegular D hg (φ x,φ y)-transportRegular D hg (x,y)| ≤ C := by
  obtain ⟨C,hC,hbound⟩ := regularValue_compact_pole_bound D hg hL hLΩ
  have hpole {x y : E} (hx : x ∈ D.region) (hy : y ∈ L) :
      |transportRegular D hg (x,y)| ≤ C := hbound x (subset_closure hx) y hy
  have hfirst {x y : E} (hx : x ∈ L) (hy : y ∈ D.region) :
      |transportRegular D hg (x,y)| ≤ C := by
    change |Perron.regularValue D hg x y| ≤ C
    rw [Perron.regularValue_symmetric D hg (hLΩ hx) hy]
    exact hpole hy hx
  refine ⟨2*C,by positivity,?_⟩
  intro x hx y hy
  by_cases hfx : φ x=x
  · by_cases hfy : φ y=y
    · simp only [hfx,hfy,sub_self,abs_zero]; positivity
    · obtain ⟨hyL,hφyL⟩ := RobinMinimum.moved_point_and_image_in_support hinj hid hfy
      exact (abs_sub _ _).trans (by linarith [hpole (hφΩ hx) hφyL,hpole hx hyL])
  · obtain ⟨hxL,hφxL⟩ := RobinMinimum.moved_point_and_image_in_support hinj hid hfx
    exact (abs_sub _ _).trans (by linarith [hfirst hφxL (hφΩ hy),hfirst hxL hy])

theorem transport_green_difference_bounded (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) {L : Set E}
    (hL : IsCompact L) (hLΩ : L ⊆ D.region)
    (φ : E → E) (hinj : Function.Injective φ) (hφΩ : MapsTo φ D.region D.region)
    (hid : ∀x,x∉L → φ x=x)
    {K : ℝ} (hK : 1 ≤ K)
    (hupper : ∀x y,‖φ x-φ y‖ ≤ K*‖x-y‖)
    (hlower : ∀x y,‖x-y‖ ≤ K*‖φ x-φ y‖) :
    ∃C:ℝ,0 < C ∧ ∀x∈D.region,∀y∈D.region,
      |transportGreen D hg (φ x,φ y)-transportGreen D hg (x,y)| ≤ C := by
  obtain ⟨C,hC,hreg⟩ := transport_regular_difference_bounded D hg hL hLΩ φ hinj hφΩ hid
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨Real.log K/(2*Real.pi)+C,by positivity,?_⟩
  intro x hx y hy
  have hlogs : |Real.log ‖φ x-φ y‖-Real.log ‖x-y‖| ≤ Real.log K := by
    by_cases hxy : x=y
    · simp only [hxy,sub_self,norm_zero,Real.log_zero,abs_zero];exact hlogK
    · exact RobinMinimum.logarithmic_distance_difference_bound hK
        (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hxy (hinj h))))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (hupper x y) (hlower x y)
  have he : transportGreen D hg (φ x,φ y)-transportGreen D hg (x,y) =
      -(Real.log ‖φ x-φ y‖-Real.log ‖x-y‖)/(2*Real.pi)-
        (transportRegular D hg (φ x,φ y)-transportRegular D hg (x,y)) := by
    simp only [transportGreen_eq_log];ring
  rw [he]
  apply (abs_sub _ _).trans
  have hh : |-(Real.log ‖φ x-φ y‖-Real.log ‖x-y‖)/(2*Real.pi)| ≤ Real.log K/(2*Real.pi) := by
    rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact div_le_div_of_nonneg_right hlogs (by positivity)
  exact add_le_add hh (hreg x hx y hy)

theorem transport_green_difference_continuousAt_diagonal (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (φ : E → E) (hφ : Continuous φ) {a b:E} (ha:a∈D.region) (hbΩ:b∈D.region)
    (hlocal : ∀ᶠx in 𝓝 a,φ x=x+(b-a)) :
    ContinuousAt (fun z:E × E => transportGreen D hg (φ z.1,φ z.2)-
      transportGreen D hg z) (a,a) ∧
    transportGreen D hg (φ a,φ a)-transportGreen D hg (a,a) =
      Perron.robinValue D hg a-Perron.robinValue D hg b := by
  have hφa : φ a=b := by simpa only [add_sub_cancel] using hlocal.self_of_nhds
  have hregA := ((Perron.regularValue_joint_C2 D hg) (a,a) ⟨ha,ha⟩).continuousWithinAt.continuousAt
    ((D.isOpen.prod D.isOpen).mem_nhds ⟨ha,ha⟩)
  have hregB := ((Perron.regularValue_joint_C2 D hg) (b,b) ⟨hbΩ,hbΩ⟩).continuousWithinAt.continuousAt
    ((D.isOpen.prod D.isOpen).mem_nhds ⟨hbΩ,hbΩ⟩)
  have hcomp : ContinuousAt (fun z:E × E => transportRegular D hg (φ z.1,φ z.2)) (a,a) := by
    have hh : ContinuousAt (transportRegular D hg) (φ a,φ a) := by
      rw [hφa]
      change ContinuousAt (fun z : E × E => Perron.regularValue D hg z.1 z.2) (b,b)
      exact hregB
    exact hh.comp (x := (a,a)) (f := fun z:E × E => (φ z.1,φ z.2)) (by fun_prop)
  have he : (fun z:E × E => transportGreen D hg (φ z.1,φ z.2)-transportGreen D hg z)
      =ᶠ[𝓝 (a,a)] (fun z => transportRegular D hg z-transportRegular D hg (φ z.1,φ z.2)) := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hlocal,
      continuous_snd.continuousAt.tendsto.eventually hlocal] with z hx hy
    have hdiff : φ z.1-φ z.2=z.1-z.2 := by rw [hx,hy];abel
    simp only [transportGreen_eq_log,hdiff];ring
  refine ⟨(hregA.sub hcomp).congr he.symm,?_⟩
  simp only [hφa,transportGreen_eq_log,Perron.robinValue_eq_regularValue_diagonal,transportRegular,sub_self,norm_zero,Real.log_zero,
    neg_zero,zero_div,zero_sub]
  ring

end PlanarArxiv.Concentration
