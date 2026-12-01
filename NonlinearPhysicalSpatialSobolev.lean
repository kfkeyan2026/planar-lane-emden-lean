import NonlinearSpatialWeakH2Increment
import ResidualPotentialPrefactors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem scalar_three_bounds_from_profile {F profile : ℝ → ℝ}
    {b e : E → ℝ} {Ω : Set E} {H C : ℝ}
    (hjet : ∀r≥0,∀n : ℕ,n ≤ 3 → ∀t : ℝ,|t| ≤ H+1 →
      |iteratedDeriv n F (profile r+t)| ≤ C)
    (hbe : ∀x∈Ω,b x=profile ‖x‖+e x ∧ |e x| ≤ H) :
    ∀x∈Ω,∀t : ℝ,|t| ≤ 1 → |deriv F (b x+t)| ≤ C ∧
      |deriv (deriv F) (b x+t)| ≤ C ∧ |deriv (deriv (deriv F)) (b x+t)| ≤ C := by
  intro x hx t ht
  have hs : |e x+t| ≤ H+1 := (abs_add_le _ _).trans (add_le_add (hbe x hx).2 ht)
  refine ⟨?_,?_,?_⟩
  · simpa only [iteratedDeriv_one,(hbe x hx).1,add_assoc] using
      hjet ‖x‖ (norm_nonneg _) 1 (by omega) (e x+t) hs
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,(hbe x hx).1,add_assoc] using
      hjet ‖x‖ (norm_nonneg _) 2 (by omega) (e x+t) hs
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,(hbe x hx).1,add_assoc] using
      hjet ‖x‖ (norm_nonneg _) 3 le_rfl (e x+t) hs

/-- Actual physical paired nonlinear forcing, on a fixed rescaled region.
Every scalar derivative and every amplitude-ratio bound is supplied by the
proved finite profiles and explicit amplitudes. The genuine correction H2
size remains visible; no target source W22 bound is assumed. -/
theorem uniform_actual_physical_spatial_w22
    {k₀ k₁ m l upper H E₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l upper)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hH : 0 ≤ H) (hE : 0 ≤ E₀) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧ ∀p κ s ell : ℝ,
      P ≤ p → κ∈Icc k₀ k₁ → s∈Icc l upper → |ell| ≤ E₀ →
      3 < p ∧ 3 < κ*p ∧ ∀sol : PowerSolution p (κ*p) s,
      let L := p*concentrationRate κ+ell
      let A := amplitudeU p (κ*p) L
      let B := amplitudeV p (κ*p) L
      let δ := Real.exp (-L)
      ∀Ω : Set E,IsOpen Ω → Bornology.IsBounded Ω →
      ∀bV ψ eV bU φ eU : E → ℝ,∀M a : ℝ,
      0 ≤ M → 0 ≤ a → (p/B)*a ≤ 1 → ((κ*p)/A)*a ≤ 1 →
      ContDiffOn ℝ 2 bV Ω → ContDiffOn ℝ 2 ψ Ω →
      ContDiffOn ℝ 2 bU Ω → ContDiffOn ℝ 2 φ Ω →
      (∀x∈Ω,bV x=sol.v ‖x‖+eV x ∧ |eV x| ≤ H) →
      (∀x∈Ω,bU x=sol.u ‖x‖+eU x ∧ |eU x| ≤ H) →
      (∀x∈Ω,‖fderiv ℝ bV x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 bV x‖ ≤ M) →
      (∀x∈Ω,‖fderiv ℝ bU x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 bU x‖ ≤ M) →
      (∀x∈Ω,|ψ x| ≤ a ∧ ‖fderiv ℝ ψ x‖ ≤ a) →
      (∀x∈Ω,|φ x| ≤ a ∧ ‖fderiv ℝ φ x‖ ≤ a) →
      ∀wψ : DeGiorgi.MemW1pWitness 2 ψ Ω,
      ∀wψd : ∀i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => wψ.weakGrad x i) Ω,
      ∀wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      ∀wφd : ∀i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => wφ.weakGrad x i) Ω,
      HasActualW22Bound
        (fun x => δ^2*((max ((B/p)*(p+bV x)+ψ x) 0)^p-(max ((B/p)*(p+bV x)) 0)^p)) Ω
        (C*(16*w22Size wψ wψd+a*(4*M^2+16*M+9)*(volume Ω).toReal^(1/2 : ℝ))) ∧
      HasActualW22Bound
        (fun x => δ^2*((max ((A/(κ*p))*(κ*p+bU x)+φ x) 0)^(κ*p)-
          (max ((A/(κ*p))*(κ*p+bU x)) 0)^(κ*p))) Ω
        (C*(16*w22Size wφ wφd+a*(4*M^2+16*M+9)*(volume Ω).toReal^(1/2 : ℝ))) := by
  obtain ⟨P₁,D,hP₁,hD,hbound⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 3
    (by linarith : 0 ≤ H+1)
  obtain ⟨P₂,B₀,_hP₂,hB₀,hpref⟩ := actual_potential_prefactors_uniform hk₀ hk hE
  refine ⟨max P₁ P₂,B₀*D,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨_,_,hp3,hq3,_,_,hdec⟩ := hbound p κ s ((le_max_left _ _).trans hp) hκ hs
  obtain ⟨_,_,_hcu,hcu,_hcv,hcv⟩ := hpref p κ ell ((le_max_right _ _).trans hp) hκ hell
  refine ⟨by simpa using hp3,by simpa using hq3,?_⟩
  intro sol L A B δ Ω hΩ hb bV ψ eV bU φ eU M a hM ha hsmallV hsmallU hbVC hψ hbUC hφ hbeV hbeU hbaseV hbaseU hcψ hcφ wψ wψd wφ wφd
  have hz : |(0 : ℝ)| ≤ H+1 := by simpa using (show 0 ≤ H+1 by linarith)
  have hK (r : ℝ) (hr : 0 ≤ r) : D*(1+r)^(-m) ≤ D := by
    have hh := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ 1+r)
      (by linarith : -m ≤ 0)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hD.le
  have hscV := scalar_three_bounds_from_profile
    (fun r hr n hn t ht => ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (hdec sol n hn r hr t 0 ht hz)).trans (hK r hr)) hbeV
  have hscU := scalar_three_bounds_from_profile
    (fun r hr n hn t ht => ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (hdec sol n hn r hr 0 t hz ht)).trans (hK r hr)) hbeU
  have hp3' : 3 < p := by simpa using hp3
  have hq3' : 3 < κ*p := by simpa using hq3
  have hV := actual_physical_source_increment_w22 hΩ hb hp3' (by linarith) L
    hbVC hψ wψ wψd hD.le hM ha hsmallV hbaseV hcψ hscV
  have hU := actual_physical_source_increment_w22_other hΩ hb (by linarith) hq3' L
    hbUC hφ wφ wφd hD.le hM ha hsmallU hbaseU hcφ hscU
  have hWψ : 0 ≤ w22Size wψ wψd := w22Size_nonneg wψ wψd
  have hWφ : 0 ≤ w22Size wφ wφd := w22Size_nonneg wφ wφd
  constructor
  · apply hV.mono
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcu hD.le)
      (by positivity)
  · apply hU.mono
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcv hD.le)
      (by positivity)

end RadialPower.Residual.Spatial
