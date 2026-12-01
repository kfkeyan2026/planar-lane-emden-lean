import PaperMulticoreOriginalEntry
import Mathlib.Algebra.Order.Field.Pi

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- A single physical radius separates all finite interior cores. -/
theorem finite_cores_eight_radius (D : Domain) (F : Finset (closure D.region))
    (hF : ∀a∈F,(a:Plane)∈D.region) :
    ∃ρ>0,(∀a∈F,closedBall (a:Plane) (8*ρ)⊆D.region) ∧
      ∀a∈F,∀b∈F,b≠a→Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)) := by
  classical
  let J := {a // a∈F}
  have hlocal (a:J) := finite_interior_isolating_radius D.isOpen (F.image Subtype.val) (hF a a.2)
  choose r hr hb hs using hlocal
  obtain ⟨t,ht,htr⟩ := Pi.exists_forall_pos_add_lt (x:=fun _:J=>(0:ℝ)) (y:=r) hr
  have htr' (a:J) : t<r a := by simpa only [zero_add] using htr a
  refine ⟨t/32,by positivity,?_,?_⟩
  · intro a ha
    apply (closedBall_subset_closedBall (show 8*(t/32)≤r ⟨a,ha⟩ by linarith [htr' ⟨a,ha⟩])).trans
    exact hb ⟨a,ha⟩
  · intro a ha b hbF hne
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    have hd := hs ⟨a,ha⟩ (b:Plane) (Finset.mem_image.mpr ⟨b,hbF,rfl⟩)
      (fun he=>hne (Subtype.ext he))
    have hu : dist (b:Plane) (a:Plane)≤16*(t/32) := by
      calc
        dist (b:Plane) (a:Plane)≤dist (b:Plane) x+dist x (a:Plane) := dist_triangle _ _ _
        _≤16*(t/32) := by
          have hx1 := mem_closedBall.mp hxa
          have hx2 := mem_closedBall.mp hxb
          rw [dist_comm (b:Plane) x]
          linarith
    linarith [htr' ⟨a,ha⟩]

/-- Genuine maximizers are chosen simultaneously at every core, including
the finitely many terms irrelevant to the limiting assertions. -/
theorem finite_cores_peak_selection {D : Domain} {p q : ℕ→ℝ}
    (Z : ∀n,Solution D (p n) (q n)) (F : Finset (closure D.region))
    {ρ:ℝ} (hρ:0<ρ) (hball:∀a∈F,closedBall (a:Plane) (8*ρ)⊆D.region) :
    ∃ξ:closure D.region→ℕ→Plane,∀a∈F,∀n,
      ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n) := by
  classical
  have hh (a:closure D.region) (ha:a∈F) := actual_v_peak_points_exist Z
    (by positivity : 0<4*ρ)
    ((closedBall_subset_closedBall (by linarith : 4*ρ≤8*ρ)).trans (hball a ha))
  choose ξ hξ using hh
  refine ⟨fun a=>if ha:a∈F then ξ a ha else fun _=>a,?_⟩
  intro a ha n
  simpa only [dif_pos ha] using hξ a ha n

end PlanarArxiv.Multicore
