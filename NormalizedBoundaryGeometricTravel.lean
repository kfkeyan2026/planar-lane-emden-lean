import NormalizedBoundaryCapLocalization
import NormalizedBoundaryReflectionCap
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace PlanarPDE.NormalizedBoundary

theorem positive_directional_derivative_neighborhood {f : Plane → ℝ} {x₀ e₀ : Plane}
    (hf : ContDiffAt ℝ 1 f x₀) (hpos : 0 < fderiv ℝ f x₀ e₀) :
    ∃ r : ℝ, 0 < r ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ ball x₀ r, ∀ e ∈ ball e₀ ε,
        DifferentiableAt ℝ f y ∧ 0 < fderiv ℝ f y e := by
  have hc : ContinuousAt (fun z : Plane × Plane => (fderiv ℝ f z.1) z.2) (x₀,e₀) :=
    ((hf.continuousAt_fderiv (by norm_num)).comp continuousAt_fst).clm_apply continuousAt_snd
  have hp : ∀ᶠ z : Plane × Plane in 𝓝 (x₀,e₀), 0 < (fderiv ℝ f z.1) z.2 :=
    hc.eventually (lt_mem_nhds hpos)
  obtain ⟨a,ha,hap⟩ := Metric.mem_nhds_iff.mp hp
  have hd : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono (fun _ h=>h.differentiableAt (by norm_num))
  obtain ⟨b,hb,hbd⟩ := Metric.mem_nhds_iff.mp hd
  refine ⟨min a b,lt_min ha hb,a,ha,?_⟩
  intro y hy e he
  have hpair : (y,e)∈ball (x₀,e₀) a := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨lt_of_lt_of_le hy (min_le_left a b),he⟩
  exact ⟨hbd ((ball_subset_ball (min_le_right a b)) hy),hap hpair⟩

/-- A genuinely positive directional derivative makes each short interior
segment strictly increase the same local defining function. -/
theorem defining_function_segment_strict {f : Plane → ℝ} {x₀ x e : Plane}
    {r L : ℝ} (_hr : 0 < r) (he : ‖e‖=1) (hx : x∈ball x₀ (r/2))
    (hL : 0 < L) (hLr : L ≤ r/2)
    (hd : ∀ y ∈ ball x₀ r, DifferentiableAt ℝ f y ∧ 0 < fderiv ℝ f y e) :
    x+L • e ∈ ball x₀ r ∧ f x < f (x+L • e) := by
  have hline (t : ℝ) (ht : t∈Icc 0 L) : x+t • e∈ball x₀ r := by
    rw [mem_ball,dist_eq_norm]
    calc
      ‖x+t • e-x₀‖ = ‖(x-x₀)+t • e‖ := by congr 1; abel
      _ ≤ ‖x-x₀‖+‖t • e‖ := norm_add_le _ _
      _ = dist x x₀+t := by rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg ht.1,dist_eq_norm]
      _ < r := by have hxx : dist x x₀<r/2 := hx; linarith [ht.2]
  let g : ℝ → ℝ := fun t=>f (x+t • e)
  have hg (t : ℝ) (ht : t∈Icc 0 L) : HasDerivAt g (fderiv ℝ f (x+t • e) e) t := by
    have hh : HasDerivAt (fun s : ℝ=>x+s • e) e t := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const e).const_add x
    exact (hd _ (hline t ht)).1.hasFDerivAt.comp_hasDerivAt t hh
  have hm : StrictMonoOn g (Icc 0 L) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      exact (hg t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t∈Icc 0 L := interior_subset ht
      rw [(hg t ht').deriv]
      exact (hd _ (hline t ht')).2
  refine ⟨hline L ⟨hL.le,le_rfl⟩,?_⟩
  simpa only [g,zero_smul,add_zero] using hm ⟨le_rfl,hL.le⟩ ⟨hL.le,le_rfl⟩ hL

/-- Compact unique sphere contact and a genuine local defining function
give a fixed reflection interval for an open cone of directions. -/
theorem compact_contact_actual_reflection_travel
    {Ω : Set Plane} {x₀ e₀ : Plane} {R : ℝ} {f : Plane → ℝ}
    (hK : IsCompact (closure Ω)) (hR : 0 < R)
    (hKR : closure Ω ⊆ closedBall (0 : Plane) R)
    (hstrict : ∀ x ∈ closure Ω, x≠x₀ → ‖x‖<R)
    (he₀ : ‖e₀‖=1) (hheight : ⟪e₀,x₀⟫_ℝ = -R)
    (hf : ContDiffAt ℝ 1 f x₀) (hf₀ : f x₀=0)
    (hpos : 0 < fderiv ℝ f x₀ e₀)
    (hgerm : ∀ᶠ y in 𝓝 x₀, y∈Ω ↔ 0<f y) :
    ∃ δ : ℝ, 0<δ ∧ δ≤R/4 ∧ ∃ ε : ℝ, 0<ε ∧
      (∀ e : Plane, ‖e‖=1 → dist e e₀<ε →
        ∀ s∈Icc (-R) (-R+δ),
          MapsTo (planeReflection e s) (reflectionCap Ω e s) Ω) ∧
      planeReflection e₀ (-R+δ/2) x₀ ∈ Ω := by
  obtain ⟨r,hr,ε,hε,hder⟩ := positive_directional_derivative_neighborhood hf hpos
  obtain ⟨b,hb,hbg⟩ := Metric.mem_nhds_iff.mp hgerm
  let w := min r b
  have hw : 0<w := lt_min hr hb
  have hwr : w≤r := min_le_left _ _
  have hwb : w≤b := min_le_right _ _
  obtain ⟨d,hd,hdR,hlow,hcap⟩ := compact_unique_sphere_contact_cap_localization
    hK hR hKR hstrict (ball_mem_nhds x₀ (by positivity : 0<w/4))
  let δ := min d (w/8)
  have hδ : 0<δ := lt_min hd (by positivity)
  have hδd : δ≤d := min_le_left _ _
  have hδw : δ≤w/8 := min_le_right _ _
  have hlocal (y : Plane) (hy : y∈ball x₀ w) : y∈Ω ↔ 0<f y :=
    hbg ((ball_subset_ball hwb) hy)
  have hderw (e : Plane) (he : dist e e₀<ε) (y : Plane) (hy : y∈ball x₀ w) :
      DifferentiableAt ℝ f y ∧ 0<fderiv ℝ f y e :=
    hder y ((ball_subset_ball hwr) hy) e he
  refine ⟨δ,hδ,hδd.trans hdR,ε,hε,?_,?_⟩
  · intro e he hnear s hs x hx
    have hxK : x∈closure Ω := subset_closure hx.1
    have hxheight : ⟪e,x⟫_ℝ<s := hx.2
    have hsupper : s≤-R+δ := hs.2
    have hxc : x∈ball x₀ (w/4) := hcap e he x hxK (by linarith)
    have hxs : x∈ball x₀ (w/2) := (ball_subset_ball (by linarith)) hxc
    let L := 2*(s-⟪e,x⟫_ℝ)
    have hL : 0<L := by dsimp [L]; linarith
    have hLw : L≤w/2 := by
      have hl := hlow e he x hxK
      dsimp [L]
      linarith [hs.2]
    obtain ⟨hendpoint,hincr⟩ := defining_function_segment_strict hw he hxs hL hLw
      (hderw e hnear)
    rw [planeReflection_formula he]
    apply (hlocal _ hendpoint).mpr
    have hxlocal : x∈ball x₀ w := (ball_subset_ball (by linarith)) hxc
    exact ((hlocal x hxlocal).mp hx.1).trans hincr
  · have hxlocal : x₀∈ball x₀ (w/2) := mem_ball_self (by positivity)
    obtain ⟨hendpoint,hincr⟩ := defining_function_segment_strict hw he₀ hxlocal hδ
      (by linarith : δ≤w/2) (hderw e₀ (by simpa only [dist_self] using hε))
    have heq : planeReflection e₀ (-R+δ/2) x₀=x₀+δ • e₀ := by
      rw [planeReflection_formula he₀,hheight]
      congr 2
      ring
    rw [heq]
    apply (hlocal _ hendpoint).mpr
    rwa [hf₀] at hincr

end PlanarPDE.NormalizedBoundary
