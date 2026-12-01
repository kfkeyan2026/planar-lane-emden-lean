import KnownEntireStrictAlternative
import KnownEntireMaximum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary

theorem planeReflection_comp {e : Plane} (he : ‖e‖=1) (s t : ℝ) (x : Plane) :
    planeReflection e s (planeReflection e t x)=x+(2*(s-t)) • e := by
  rw [planeReflection_formula he,planeReflection_coordinate he,planeReflection_formula he]
  module

theorem reflection_plane_unique_of_negative_infinity {u : Plane→ℝ}
    (hu : Tendsto u (cocompact Plane) atBot)
    {e : Plane} (he : ‖e‖=1) {s t : ℝ}
    (hs : ∀x,u (planeReflection e s x)=u x)
    (ht : ∀x,u (planeReflection e t x)=u x) : s=t := by
  by_contra hne
  let a : Plane := (2*(s-t)) • e
  have hap : 0<‖a‖ := by
    simp only [a,norm_smul,Real.norm_eq_abs,he,mul_one]
    exact abs_pos.mpr (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
  have hperiod : ∀x,u (x+a)=u x := by
    intro x
    change u (x+(2*(s-t)) • e)=u x
    rw [←planeReflection_comp he s t x,hs,ht]
  have hn : ∀n:ℕ,u ((n:ℝ) • a)=u 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,hperiod,ih]
  have htend : Tendsto (fun n:ℕ=>(n:ℝ) • a) atTop (cocompact Plane) := by
    rw [←Metric.cobounded_eq_cocompact,←tendsto_norm_atTop_iff_cobounded]
    have hh := (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop).atTop_mul_const hap
    simpa only [norm_smul,Real.norm_eq_abs,Nat.abs_cast] using hh
  have hevent := (hu.comp htend).eventually_le_atBot (u 0-1)
  obtain ⟨n,hnn⟩ := hevent.exists
  change u ((n:ℝ) • a)≤u 0-1 at hnn
  rw [hn n] at hnn
  linarith

theorem reflected_order_of_all_left_planes {u v : Plane→ℝ}
    (hu : Continuous u) (hv : Continuous v) {e : Plane} (he : ‖e‖=1) {s : ℝ}
    (hleft : ∀t<s,EntireReflectedOrder u v e t) : EntireReflectedOrder u v e s := by
  intro x hx
  rcases lt_or_eq_of_le hx with hlt|heq
  · have hR : Continuous (fun t:ℝ=>planeReflection e t x) := by
      unfold planeReflection
      fun_prop
    have hU : Tendsto (fun t=>u (planeReflection e t x)) (𝓝[<] s)
        (𝓝 (u (planeReflection e s x))) :=
      (hu.comp hR).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hV : Tendsto (fun t=>v (planeReflection e t x)) (𝓝[<] s)
        (𝓝 (v (planeReflection e s x))) :=
      (hv.comp hR).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hevent : ∀ᶠt in 𝓝[<] s,u x≤u (planeReflection e t x) ∧ v x≤v (planeReflection e t x) := by
      filter_upwards [self_mem_nhdsWithin,((lt_mem_nhds hlt).filter_mono nhdsWithin_le_nhds)] with t ht hxt
      exact hleft t ht x hxt.le
    exact ⟨ge_of_tendsto hU (hevent.mono fun t ht=>ht.1),
      ge_of_tendsto hV (hevent.mono fun t ht=>ht.2)⟩
  · rw [planeReflection_fixed he heq]
    exact ⟨le_rfl,le_rfl⟩

theorem interval_of_reflected_orders_bounded {u v : Plane→ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hinf : Tendsto u (cocompact Plane) atBot) {x₀ : Plane}
    (hmax : IsMaxOn u univ x₀) {e : Plane} (he : ‖e‖=1) {s : ℝ}
    (hall : ∀ t ≤ s, EntireReflectedOrder u v e t) : s≤⟪e,x₀⟫_ℝ := by
  by_contra hn
  have hc : ⟪e,x₀⟫_ℝ < s := lt_of_not_ge hn
  let t := (⟪e,x₀⟫_ℝ+s)/2
  have ht : ⟪e,x₀⟫_ℝ < t := by dsimp[t];linarith
  have hts : t<s := by dsimp[t];linarith
  have hcontact (z : ℝ) (hcz : ⟪e,x₀⟫_ℝ < z) (hz : z ≤ s) :
      ∀x,u (planeReflection e z x)=u x ∧ v (planeReflection e z x)=v x := by
    apply component_contact_forces_entire_symmetry hu hv hpu hpv he (hall z hz) hcz
    exact le_antisymm (hmax (mem_univ _)) ((hall z hz) x₀ hcz.le).1
  have hh := reflection_plane_unique_of_negative_infinity hinf he
    (fun x=>(hcontact s hc le_rfl x).1) (fun x=>(hcontact t ht hts.le x).1)
  linarith

end PlanarPDE.KnownEntire
