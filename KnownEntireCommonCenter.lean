import NormalizedBoundaryReflection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary

/-- An actual maximum lies on the critical reflection plane. Strict
comparison is required only before that plane; at the plane it is equality. -/
theorem critical_plane_through_maximum {u : Plane → ℝ} {x₀ e : Plane} {s : ℝ}
    (hmax : IsMaxOn u univ x₀) (he : ‖e‖=1)
    (hsym : ∀x,u (planeReflection e s x)=u x)
    (hstrict : ∀t<s,∀x,⟪e,x⟫_ℝ<t → u x<u (planeReflection e t x)) :
    s=⟪e,x₀⟫_ℝ := by
  have hleft (x : Plane) (hx : ⟪e,x⟫_ℝ<s) : u x<u x₀ := by
    let t := (⟪e,x⟫_ℝ+s)/2
    have ht : t<s := by dsimp only [t]; linarith
    have hxt : ⟪e,x⟫_ℝ<t := by dsimp only [t]; linarith
    exact (hstrict t ht x hxt).trans_le (hmax (mem_univ _))
  rcases lt_trichotomy ⟪e,x₀⟫_ℝ s with hlt | heq | hgt
  · exact False.elim (lt_irrefl _ (hleft x₀ hlt))
  · exact heq.symm
  · have hx : ⟪e,planeReflection e s x₀⟫_ℝ<s := by
      rw [planeReflection_coordinate he]
      linarith
    have hh := hleft (planeReflection e s x₀) hx
    rw [hsym x₀] at hh
    exact False.elim (lt_irrefl _ hh)

theorem centered_reflection_translation {e : Plane} (he : ‖e‖=1) (x₀ x : Plane) :
    planeReflection e ⟪e,x₀⟫_ℝ (x₀+x)=x₀+planeReflection e 0 x := by
  rw [planeReflection_formula he,planeReflection_formula he,inner_add_right]
  module

theorem radial_about_center_of_reflections (u : Plane → ℝ) (x₀ : Plane)
    (hsym : ∀e:Plane,‖e‖=1 → ∀x,u (planeReflection e ⟪e,x₀⟫_ℝ x)=u x) :
    ∀x y:Plane,‖x-x₀‖=‖y-x₀‖ → u x=u y := by
  intro x y hnorm
  by_cases hxy : x=y
  · exact congrArg u hxy
  let a := x-x₀
  let b := y-x₀
  have hn : ‖a-b‖≠0 := norm_ne_zero_iff.mpr (by
    dsimp only [a,b]
    simpa only [sub_sub_sub_cancel_right] using sub_ne_zero.mpr hxy)
  let e : Plane := ‖a-b‖⁻¹ • (a-b)
  have he : ‖e‖=1 := by
    simp only [e,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn]
  have hspan : (ℝ ∙ e)=ℝ ∙ (a-b) :=
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)) _
  have href : planeReflection e 0 a=b := by
    simp only [planeReflection,mul_zero,zero_smul,zero_add,hspan]
    exact Submodule.reflection_sub hnorm
  have hx : x=x₀+a := by dsimp only [a]; module
  have hy : y=x₀+b := by dsimp only [b]; module
  have hh := hsym e he x
  rw [hx,centered_reflection_translation he,href,←hy] at hh
  simpa only [←hx] using hh.symm

/-- Pure geometry turns the actual directional moving-plane conclusions
into a single common center for both fields and strict radial decrease. -/
theorem common_center_of_directional_reflections (u v : Plane → ℝ) (x₀ : Plane)
    (hmax : IsMaxOn u univ x₀)
    (hplanes : ∀e:Plane,‖e‖=1 → ∃s:ℝ,
      (∀x,u (planeReflection e s x)=u x ∧ v (planeReflection e s x)=v x) ∧
      (∀t<s,∀x,⟪e,x⟫_ℝ<t → u x<u (planeReflection e t x) ∧ v x<v (planeReflection e t x))) :
    (∀x y:Plane,‖x-x₀‖=‖y-x₀‖ → u x=u y ∧ v x=v y) ∧
    (∀e:Plane,‖e‖=1 → ∀r s:ℝ,0 ≤ r → r<s →
      u (x₀+s • e)<u (x₀+r • e) ∧ v (x₀+s • e)<v (x₀+r • e)) := by
  have haxes (e : Plane) (he : ‖e‖=1) :
      (∀x,u (planeReflection e ⟪e,x₀⟫_ℝ x)=u x ∧ v (planeReflection e ⟪e,x₀⟫_ℝ x)=v x) ∧
      (∀t<⟪e,x₀⟫_ℝ,∀x,⟪e,x⟫_ℝ<t → u x<u (planeReflection e t x) ∧ v x<v (planeReflection e t x)) := by
    obtain ⟨s,hs,ht⟩ := hplanes e he
    have heq := critical_plane_through_maximum hmax he (fun x => (hs x).1) (fun t hts x hx => (ht t hts x hx).1)
    rw [heq] at hs ht
    exact ⟨hs,ht⟩
  refine ⟨?_,?_⟩
  · intro x y hnorm
    exact ⟨radial_about_center_of_reflections u x₀ (fun e he t => ((haxes e he).1 t).1) x y hnorm,
      radial_about_center_of_reflections v x₀ (fun e he t => ((haxes e he).1 t).2) x y hnorm⟩
  · intro e he r s hr hrs
    have hne : ‖-e‖=1 := by simpa only [norm_neg] using he
    let t := ⟪-e,x₀⟫_ℝ-(r+s)/2
    have ht : t<⟪-e,x₀⟫_ℝ := by dsimp only [t]; linarith
    have hx : ⟪-e,x₀+s • e⟫_ℝ<t := by
      dsimp only [t]
      simp only [inner_add_right,inner_smul_right,inner_neg_left,real_inner_self_eq_norm_sq,he,one_pow,mul_neg,mul_one]
      linarith
    have href : planeReflection (-e) t (x₀+s • e)=x₀+r • e := by
      rw [planeReflection_formula hne]
      dsimp only [t]
      simp only [inner_add_right,inner_smul_right,inner_neg_left,real_inner_self_eq_norm_sq,he,one_pow,mul_neg,mul_one]
      module
    simpa only [href] using (haxes (-e) hne).2 t ht (x₀+s • e) hx

end PlanarPDE.KnownEntire
