import NonlinearHalfPlaneGradientL4
import NonlinearL4CompositionSobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem lpNorm_restrict_subset_le {X:Type*} [NormedAddCommGroup X]
    {Ω S:Set E} (hsub:Ω⊆S) {q:ℝ≥0∞} {f:E→X}
    (hf:MemLp f q (volume.restrict S)) :
    lpNorm f q (volume.restrict Ω) ≤ lpNorm f q (volume.restrict S) := by
  have hr:=hf.mono_measure (Measure.restrict_mono_set volume hsub)
  rw [←toReal_eLpNorm hr.aestronglyMeasurable,←toReal_eLpNorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono_set volume hsub))

/-- Genuine compact H2 functions supply every input in the L4 chain rule.
The only pointwise bounds required concern the scalar nonlinearity itself. -/
theorem halfPlane_compact_composition_W22_uniform {K:Set E} (hK:IsCompact K) :
    ∃L:ℝ,0 ≤ L ∧ ∀{Ω:Set E},IsOpen Ω → Bornology.IsBounded Ω → Ω⊆UpperHalfPlane →
      ∀{F:ℝ→ℝ} {u:E→ℝ},ContDiff ℝ 2 F → ContDiffOn ℝ 2 u UpperHalfPlane →
      ∀w:DeGiorgi.MemW1pWitness 2 u UpperHalfPlane,
      ∀wd:∀i:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>w.weakGrad x i) UpperHalfPlane,
      u =ᵐ[volume.restrict UpperHalfPlane] K.indicator u →
      ∀K₀ K₁ K₂:ℝ,0 ≤ K₀ → 0 ≤ K₁ → 0 ≤ K₂ →
      (∀x∈Ω,|F (u x)| ≤ K₀ ∧ |deriv F (u x)| ≤ K₁ ∧ |deriv (deriv F) (u x)| ≤ K₂) →
      HasActualW22Bound (fun x=>F (u x)) Ω
        (K₀*(volume Ω).toReal^(1/2:ℝ)+24*K₁*w22Size w wd+4*K₂*(L*w22Size w wd)^2) := by
  obtain ⟨L,hL,hgrad⟩:=halfPlane_compact_classical_gradient_L4_uniform hK
  refine ⟨L,hL,?_⟩
  intro Ω hΩ hb hsub F u hF hu w wd hs K₀ K₁ K₂ hK₀ hK₁ hK₂ hscalar
  have hHP:IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨hD4,hD4b⟩:=hgrad (hu.of_le (by norm_num)) w wd hs
  obtain ⟨hD2,heD2⟩:=classical_fderiv_Lp_of_weakGrad hHP (hu.of_le (by norm_num)) w w.weakGrad_memLp
  obtain ⟨hH,hHb⟩:=classical_hessian_memLp_of_w22 hHP hu w wd
  have hD2b:lpNorm (fderiv ℝ u) 2 (volume.restrict UpperHalfPlane) ≤ 2*w22Size w wd := by
    rw [heD2,←toReal_eLpNorm w.weakGrad_memLp.aestronglyMeasurable]
    have hh:=gradient_norm_toReal_le_components (by norm_num : (1:ℝ≥0∞) ≤ 2) w.weakGrad_component_memLp
    have h0: l2Size UpperHalfPlane (fun x=>w.weakGrad x 0) ≤ w22Size w wd :=
      (w12Size_partial_le w 0).trans (w22Size_first_le w wd)
    have h1: l2Size UpperHalfPlane (fun x=>w.weakGrad x 1) ≤ w22Size w wd :=
      (w12Size_partial_le w 1).trans (w22Size_first_le w wd)
    change (eLpNorm w.weakGrad 2 (volume.restrict UpperHalfPlane)).toReal ≤ _
    change (eLpNorm w.weakGrad 2 (volume.restrict UpperHalfPlane)).toReal ≤
      l2Size UpperHalfPlane (fun x=>w.weakGrad x 0)+l2Size UpperHalfPlane (fun x=>w.weakGrad x 1) at hh
    linarith
  have hres:=Measure.restrict_mono_set volume hsub
  obtain ⟨v,vd,hvb⟩:=scalar_composition_W22_of_L4 hΩ hb hF (hu.mono hsub)
    hK₀ hK₁ hK₂ hscalar (hD2.mono_measure hres) (hD4.mono_measure hres) (hH.mono_measure hres)
  refine ⟨v,vd,hvb.trans ?_⟩
  have h2:lpNorm (fderiv ℝ u) 2 (volume.restrict Ω) ≤ 2*w22Size w wd :=
    (lpNorm_restrict_subset_le hsub hD2).trans hD2b
  have h4:lpNorm (fderiv ℝ u) 4 (volume.restrict Ω) ≤ L*w22Size w wd :=
    (lpNorm_restrict_subset_le hsub hD4).trans hD4b
  have hH':lpNorm (fun x=>iteratedFDeriv ℝ 2 u x) 2 (volume.restrict Ω) ≤ 4*w22Size w wd :=
    (lpNorm_restrict_subset_le hsub hH).trans hHb
  calc
    _ ≤ K₀*(volume Ω).toReal^(1/2:ℝ)+4*K₁*(2*w22Size w wd)+
      4*K₁*(4*w22Size w wd)+4*K₂*(L*w22Size w wd)^2 := by
      gcongr
      exact lpNorm_nonneg
    _ = _ := by ring

end RadialPower.Residual.Spatial
