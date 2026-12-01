import KnownEntireInitialPlanes
import DiskAllPositiveStrongMinimum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary DiskAllPositive

theorem component_contact_forces_entire_symmetry {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    {e : Plane} (he : ‖e‖=1) {s : ℝ}
    (horder : EntireReflectedOrder u v e s)
    {x : Plane} (hx : ⟪e,x⟫_ℝ < s) (hcontact : u (planeReflection e s x)=u x) :
    ∀y,u (planeReflection e s y)=u y ∧ v (planeReflection e s y)=v y := by
  let H : Set Plane := {y | ⟪e,y⟫_ℝ < s}
  let w : Plane→ℝ := fun y=>u (planeReflection e s y)-u y
  have hH : IsOpen H := isOpen_lt (innerSL ℝ e).continuous continuous_const
  have hconn : IsPreconnected H :=
    (convex_halfSpace_lt ⟨(innerSL ℝ e).map_add,(innerSL ℝ e).map_smul⟩ s).isPreconnected
  have hr : ContDiff ℝ 2 (planeReflection e s) :=
    (planeReflection_contDiff e s).of_le (by norm_cast)
  have hw : ContDiff ℝ 2 w := (hu.comp hr).sub hu
  have hnon : ∀y∈H,0≤w y := fun y hy=>sub_nonneg.mpr (horder y hy.le).1
  have hlap : ∀y∈H,Laplacian.laplacian w y≤0 := by
    intro y hy
    have hh := (reflection_cooperative_inequalities hu hv hpu hpv e s y).1
    have hm := mul_nonneg (Real.exp_pos (v y)).le (sub_nonneg.mpr (horder y hy.le).2)
    change Real.exp (v y)*(v (planeReflection e s y)-v y)≤-Laplacian.laplacian w y at hh
    linarith
  have hall := superharmonic_zero_rigidity hH hconn hw.contDiffOn hnon hlap hx
    (by change u (planeReflection e s x)-u x=0; rw[hcontact,sub_self])
  have heu : ∀y,u (planeReflection e s y)=u y := by
    intro y
    rcases lt_trichotomy ⟪e,y⟫_ℝ s with hleft|hplane|hright
    · exact sub_eq_zero.mp (hall y hleft)
    · rw [planeReflection_fixed he hplane]
    · have hR : ⟪e,planeReflection e s y⟫_ℝ < s := by
        rw [planeReflection_coordinate he]
        linarith
      have hh := sub_eq_zero.mp (hall (planeReflection e s y) hR)
      rw [planeReflection_involutive he] at hh
      exact hh.symm
  have huEq : (fun y=>u (planeReflection e s y))=u := funext heu
  intro y
  refine ⟨heu y,Real.exp_injective ?_⟩
  have hl := congrArg (fun f : Plane→ℝ=>Laplacian.laplacian f y) huEq
  rw [planeReflection_laplacian] at hl
  linarith [hpu y,hpu (planeReflection e s y)]

theorem entire_reflection_order_alternative {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    {e : Plane} (he : ‖e‖=1) {s : ℝ}
    (horder : EntireReflectedOrder u v e s) :
    (∀x,u (planeReflection e s x)=u x ∧ v (planeReflection e s x)=v x) ∨
      (∀x,⟪e,x⟫_ℝ < s → u x<u (planeReflection e s x) ∧ v x<v (planeReflection e s x)) := by
  by_cases hs : ∀x,u (planeReflection e s x)=u x ∧ v (planeReflection e s x)=v x
  · exact Or.inl hs
  right
  intro x hx
  constructor
  · by_contra hn
    have heq := le_antisymm (le_of_not_gt hn) (horder x hx.le).1
    exact hs (component_contact_forces_entire_symmetry hu hv hpu hpv he horder hx heq)
  · by_contra hn
    have heq := le_antisymm (le_of_not_gt hn) (horder x hx.le).2
    have hswap : EntireReflectedOrder v u e s := fun y hy=>⟨(horder y hy).2,(horder y hy).1⟩
    have hout := component_contact_forces_entire_symmetry hv hu hpv hpu he hswap hx heq
    exact hs (fun y=>⟨(hout y).2,(hout y).1⟩)

end PlanarPDE.KnownEntire
