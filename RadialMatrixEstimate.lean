import RadialWeakSourceIntegrability

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

theorem weak_matrix_initial_value_estimate {n : ℕ}
    {B : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {z dz h : ℝ → (Fin n → ℝ)} {b : ℝ → ℝ}
    (hz : ContDiffOn ℝ 1 z (Ici 0))
    (hdz : ∀ i r, 0 ≤ r → AbsolutelyContinuousOnInterval (fun t => dz t i) 0 r)
    (hd : ∀ t > 0, HasDerivAt z (dz t) t)
    (hde : ∀ i, ∀ᵐ t : ℝ, 0<t → HasDerivAt (fun t => dz t i)
      ((B t (z t)+h t) i-dz t i/t) t)
    (hb : ContinuousOn b (Ici 0)) (hb0 : ∀ t ≥ 0, 0 ≤ b t)
    (hB : ∀ t ≥ 0, ‖B t‖ ≤ b t)
    (hhloc : ∀ R ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 R, ‖h t‖ ≤ M)
    (hh : IntegrableOn (fun t => radialSourceWeight t*‖h t‖) (Ioi 0))
    (hk : IntegrableOn (fun t => radialSourceWeight t*radialLogWeight t*b t) (Ioi 0)) :
    let K := ∫ t in Ioi 0,radialSourceWeight t*radialLogWeight t*b t
    (∑ i : Fin n, radialLogNorm (fun r => z r i)) ≤
      n*(Real.exp K*(1+K)+1)*(‖z 0‖+∫ t in Ioi 0,radialSourceWeight t*‖h t‖) ∧
    ∃ γ η : Fin n → ℝ, Tendsto (fun r => r • deriv z r) atTop (𝓝 γ) ∧
      Tendsto (fun r => z r-Real.log r • γ-η) atTop (𝓝 0) := by
  let f : ℝ → (Fin n → ℝ) := fun t => B t (z t)+h t
  have hsource (t : ℝ) (ht : 0 ≤ t) : ‖f t‖ ≤ b t*‖z t‖+‖h t‖ := by
    exact (norm_add_le _ _).trans (add_le_add_left
      ((B t).le_opNorm (z t) |>.trans (mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _))) _)
  have hfloc : LocallyIntegrableOn f (Ici 0) := by
    apply weak_source_locally_integrable hd hde
    intro R hR
    obtain ⟨M,hM⟩ := hhloc R hR
    obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hb.mul hz.continuousOn.norm).mono (fun t (ht : t ∈ Icc 0 R) => ht.1))
    refine ⟨D+M,fun t ht => ?_⟩
    apply (hsource t ht.1).trans
    exact add_le_add ((le_abs_self _).trans (hD t ht)) (hM t ht)
  obtain ⟨hflux,hvolterra⟩ := half_line_vector_flux_volterra hz hdz hfloc hd hde
  let K := ∫ t in Ioi 0,radialSourceWeight t*radialLogWeight t*b t
  let H := ∫ t in Ioi 0,radialSourceWeight t*‖h t‖
  let C := ‖z 0‖+H
  let D := C*Real.exp K
  have hv (r : ℝ) (hr : 0 ≤ r) : ‖z r‖/radialLogWeight r ≤ D :=
    weak_volterra_log_bound hz.continuousOn hfloc hb hb0 (fun t _ => norm_nonneg (h t))
      hh hk (fun t ht => hsource t ht.le) hvolterra hr
  have hgrowth (r : ℝ) (hr : 0 ≤ r) : ‖z r‖ ≤ D*radialLogWeight r :=
    (div_le_iff₀ (radialLogWeight_pos hr)).mp (hv r hr)
  have hfm := (hfloc.mono_set Ioi_subset_Ici_self).aestronglyMeasurable
  have hsf := weak_weighted_source_bound hfm hb0 hh hk (fun t ht => hsource t ht.le) hgrowth
  have hdf (r : ℝ) (hr : 0 ≤ r) : r*‖dz r‖ ≤ D*K+H := by
    by_cases hr0 : r=0
    · simpa only [hr0,zero_mul] using
        (weak_radial_flux_norm_bound hfm hsf.1 hflux (r := 0) le_rfl).trans hsf.2
    have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [←(hd r hrp).deriv]
    exact (weak_radial_flux_norm_bound hfm hsf.1 hflux hr).trans hsf.2
  constructor
  · have hnorm := half_line_component_norm_bound hd hv hdf
    have hHC : H ≤ C := le_add_of_nonneg_left (norm_nonneg _)
    have hNC := mul_le_mul_of_nonneg_left hHC (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    change (∑ i : Fin n,radialLogNorm (fun r => z r i)) ≤ n*(Real.exp K*(1+K)+1)*C
    dsimp only [D] at hnorm
    nlinarith only [hnorm,hNC]
  · exact ⟨∫ t in Ioi 0,t • f t,z 0-∫ t in Ioi 0,(t*Real.log t) • f t,
      radial_volterra_far_field hfm hsf.1 hvolterra hflux⟩

end PlanarRadial

#print axioms PlanarRadial.weak_matrix_initial_value_estimate
