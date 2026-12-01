import PaperLogZeroMode
import PaperLogFirstModeClassification
import PaperLogHigherModes
import LinearPlaneKernelClassification

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open Set Filter PlanarRadial RadialShooting RadialPower.LinearInverse
open scoped Topology RealInnerProductSpace

noncomputable section

namespace PlanarArxiv.LogInverse

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem actual_log_entire_translation_classification {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z =
      Real.exp ((globalSolution s).v ‖z‖) * g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z =
      Real.exp ((globalSolution s).u ‖z‖) * f z)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ,
      |f z| ≤ M * (1 + Real.log (1 + ‖z‖)) ∧
      |g z| ≤ M * (1 + Real.log (1 + ‖z‖)))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    ∃ v : ℂ, ∀ z : ℂ,
      f z = fderiv ℝ (fun x : ℂ => (globalSolution s).u ‖x‖) z v ∧
      g z = fderiv ℝ (fun x : ℂ => (globalSolution s).v ‖x‖) z v := by
  have hfin : FiniteMass (globalSolution s) := hs
  have hzero := actual_zero_angular_vanishes_of_center_zero
    (globalSolution s) hf hg hPDEf hPDEg hf0 hg0
  obtain ⟨c, d, hfirst⟩ := log_first_angular_classification
    (globalSolution s) hfin hf hg hPDEf hPDEg (by
      obtain ⟨M, hM, hbM⟩ := hb
      exact ⟨M, hM, fun z => (hbM z).1⟩)
  have hhigh := actual_log_higher_angular_vanishes
    (globalSolution s) hfin hf hg hPDEf hPDEg hb
  have hcircle : ∀ r ≥ 0, ∀ a : AddCircle (1 : ℝ),
      f (r • fourier (T := 1) 1 a) =
        (globalSolution s).du r *
          ((-2 * c) * (fourier (T := 1) 1 a).re +
            (2 * d) * (fourier (T := 1) 1 a).im) ∧
      g (r • fourier (T := 1) 1 a) =
        (globalSolution s).dv r *
          ((-2 * c) * (fourier (T := 1) 1 a).re +
            (2 * d) * (fourier (T := 1) 1 a).im) := by
    intro r hr a
    have hfr := actual_three_angular_reconstruction hf.continuous r
      (fun k hk => ⟨(hhigh k hk r hr).1, (hhigh k hk r hr).2.2.1⟩) a
    have hgr := actual_three_angular_reconstruction hg.continuous r
      (fun k hk => ⟨(hhigh k hk r hr).2.1, (hhigh k hk r hr).2.2.2⟩) a
    rw [(hzero r hr).1] at hfr
    rw [(hzero r hr).2.1] at hgr
    rcases eq_or_lt_of_le hr with heq | hpos
    · subst r
      simp only [zero_smul, hf0, hg0, (globalSolution s).initial_du,
        (globalSolution s).initial_dv, zero_mul, and_self]
    · obtain ⟨hfr1, hgr1, hfi1, hgi1⟩ := hfirst r hpos
      rw [hfr1, hfi1] at hfr
      rw [hgr1, hgi1] at hgr
      dsimp only [entireTranslationU, entireTranslationV] at hfr hgr
      constructor <;> nlinarith only [hfr, hgr]
  refine ⟨((-2 * c : ℝ) : ℂ) + ((2 * d : ℝ) : ℂ) * Complex.I, fun z => ?_⟩
  let a : AddCircle (1 : ℝ) := ((z.arg / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
  have he : fourier (T := 1) 1 a = Complex.exp ((z.arg : ℂ) * Complex.I) := by
    change fourier (T := 1) 1 ((z.arg / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [fourier_coe_apply]
    congr 1
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hz : ‖z‖ • fourier (T := 1) 1 a = z := by
    rw [he, Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I z
  have han : ‖fourier (T := 1) 1 a‖ = 1 := Circle.norm_coe _
  have hu := radial_complex_circle_derivatives (globalSolution s).equation_u
    (globalSolution s).initial_du (norm_nonneg z) han (-2 * c) (2 * d)
  have hv := radial_complex_circle_derivatives (globalSolution s).equation_v
    (globalSolution s).initial_dv (norm_nonneg z) han (-2 * c) (2 * d)
  have h := hcircle ‖z‖ (norm_nonneg z) a
  rw [hz] at h hu hv
  rw [hu.2, hv.2]
  exact h

theorem actual_log_entire_kernel_zero {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z =
      Real.exp ((globalSolution s).v ‖z‖) * g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z =
      Real.exp ((globalSolution s).u ‖z‖) * f z)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ,
      |f z| ≤ M * (1 + Real.log (1 + ‖z‖)) ∧
      |g z| ≤ M * (1 + Real.log (1 + ‖z‖)))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hgD : fderiv ℝ g 0 = 0) :
    f = 0 ∧ g = 0 := by
  obtain ⟨v, hv⟩ :=
    actual_log_entire_translation_classification hs hf hg hPDEf hPDEg hb hf0 hg0
  let A : ℝ → ℝ := massAverage (fun r => -Real.exp ((globalSolution s).u r))
  have hsource : ContinuousOn (fun r => -Real.exp ((globalSolution s).u r)) (Ici 0) :=
    (globalSolution s).equation_v.continuous_source
  have hA : ContinuousOn A (Ici 0) := by
    dsimp only [A]
    exact massAverage_continuousOn hsource (globalSolution s).planar_source_remainders.2
  have hA0 : A 0 = -Real.exp s / 2 := by
    have hu0 : (globalSolution s).u 0 = s := (globalSolution s).initial_u
    simp only [A, massAverage_zero, hu0]
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL (t : ℝ) : L t = t • v := by
    simp [L]
  have hgAt : HasFDerivAt g (0 : ℂ →L[ℝ] ℝ) (L 0) := by
    have h := (hg.differentiable (by norm_num) (0 : ℂ)).hasFDerivAt
    simpa only [map_zero, hgD] using h
  have hline : HasDerivAt (fun t : ℝ => g (L t)) 0 0 := by
    have hpath : HasDerivAt (fun t : ℝ => L t) v 0 := by
      simpa only [hL, id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    convert! hgAt.comp_hasDerivAt (0 : ℝ) hpath using 1
  have hzero := hasDerivAt_iff_tendsto_slope.mp hline
  have hnorm : Tendsto (fun t : ℝ => ‖L t‖)
      (𝓝[({0} : Set ℝ)ᶜ] 0) (𝓝[Ici (0 : ℝ)] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := L.continuous.norm.continuousAt (x := (0 : ℝ))
      simpa only [map_zero, norm_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
    · exact Filter.Eventually.of_forall (fun t => norm_nonneg (L t))
  have hlimit : Tendsto (fun t : ℝ => A ‖L t‖ * ‖v‖ ^ 2)
      (𝓝[({0} : Set ℝ)ᶜ] 0) (𝓝 (A 0 * ‖v‖ ^ 2)) :=
    ((hA 0 (by simp)).tendsto.comp hnorm).mul tendsto_const_nhds
  have hform (z : ℂ) : g z = A ‖z‖ * inner ℝ z v := by
    rw [(hv z).2,
      ((globalSolution s).equation_v.radial_hasFDerivAt_massAverage
        (globalSolution s).initial_dv z).fderiv]
    simp only [A, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hne : ∀ᶠ t : ℝ in 𝓝[({0} : Set ℝ)ᶜ] 0, t ∈ ({0} : Set ℝ)ᶜ :=
    self_mem_nhdsWithin
  have hslope : ∀ᶠ t : ℝ in 𝓝[({0} : Set ℝ)ᶜ] 0,
      slope (fun u : ℝ => g (L u)) 0 t = A ‖L t‖ * ‖v‖ ^ 2 := by
    filter_upwards [hne] with t ht
    have ht0 : t ≠ 0 := by simpa using ht
    have hinner : inner ℝ (L t) v = t * ‖v‖ ^ 2 := by
      rw [hL, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [slope, vsub_eq_sub, sub_zero, map_zero, hg0, smul_eq_mul]
    rw [hform (L t), hinner]
    field_simp [ht0]
  have hprod : A 0 * ‖v‖ ^ 2 = 0 :=
    tendsto_nhds_unique hlimit (hzero.congr' hslope)
  have hAne : A 0 ≠ 0 := by
    rw [hA0]
    exact div_ne_zero (neg_ne_zero.mpr (Real.exp_pos s).ne') (by norm_num)
  have hvnorm : ‖v‖ ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hAne
  have hvzero : v = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [hvnorm, sq_nonneg (‖v‖ : ℝ)]
  constructor
  · funext z
    simpa only [hvzero, map_zero, Pi.zero_apply] using (hv z).1
  · funext z
    simpa only [hvzero, map_zero, Pi.zero_apply] using (hv z).2

theorem actual_log_plane_kernel_zero {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution) {f g : GramPlane → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ x : GramPlane, -Laplacian.laplacian f x =
      Real.exp ((globalSolution s).v ‖x‖) * g x)
    (hPDEg : ∀ x : GramPlane, -Laplacian.laplacian g x =
      Real.exp ((globalSolution s).u ‖x‖) * f x)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : GramPlane,
      |f x| ≤ M * (1 + Real.log (1 + ‖x‖)) ∧
      |g x| ≤ M * (1 + Real.log (1 + ‖x‖)))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hgD : fderiv ℝ g 0 = 0) :
    f = 0 ∧ g = 0 := by
  let e : ℂ ≃ₗᵢ[ℝ] GramPlane := Complex.orthonormalBasisOneI.repr
  have hfc : ContDiff ℝ 2 (f ∘ e) := hf.comp e.toContinuousLinearEquiv.contDiff
  have hgc : ContDiff ℝ 2 (g ∘ e) := hg.comp e.toContinuousLinearEquiv.contDiff
  have hpf (z : ℂ) : -Laplacian.laplacian (f ∘ e) z =
      Real.exp ((globalSolution s).v ‖z‖) * (g ∘ e) z := by
    rw [e.laplacian_comp]
    simpa only [e.norm_map, Function.comp_apply] using hPDEf (e z)
  have hpg (z : ℂ) : -Laplacian.laplacian (g ∘ e) z =
      Real.exp ((globalSolution s).u ‖z‖) * (f ∘ e) z := by
    rw [e.laplacian_comp]
    simpa only [e.norm_map, Function.comp_apply] using hPDEg (e z)
  have hbc : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ,
      |(f ∘ e) z| ≤ M * (1 + Real.log (1 + ‖z‖)) ∧
      |(g ∘ e) z| ≤ M * (1 + Real.log (1 + ‖z‖)) := by
    obtain ⟨M, hM, hbM⟩ := hb
    exact ⟨M, hM, fun z => by
      simpa only [Function.comp_apply, e.norm_map] using hbM (e z)⟩
  have hgAt : HasFDerivAt g (0 : GramPlane →L[ℝ] ℝ) (e 0) := by
    have h := (hg.differentiable (by norm_num) (0 : GramPlane)).hasFDerivAt
    simpa only [map_zero, hgD] using h
  have hgDc : fderiv ℝ (g ∘ e) 0 = 0 := by
    have h := hgAt.comp (0 : ℂ) e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    simpa using h.fderiv
  obtain ⟨hfc0, hgc0⟩ :=
    actual_log_entire_kernel_zero hs hfc hgc hpf hpg hbc
      (by simpa only [Function.comp_apply, map_zero] using hf0)
      (by simpa only [Function.comp_apply, map_zero] using hg0) hgDc
  constructor
  · funext x
    simpa only [Function.comp_apply, e.apply_symm_apply, Pi.zero_apply] using congrFun hfc0 (e.symm x)
  · funext x
    simpa only [Function.comp_apply, e.apply_symm_apply, Pi.zero_apply] using congrFun hgc0 (e.symm x)

end PlanarArxiv.LogInverse
