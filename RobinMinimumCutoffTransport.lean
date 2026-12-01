import RobinMinimumGreenPairingIdentity
import RobinMinimumLocalizedIntegrable

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarPDE.RobinMinimum
open GreenQuotient LeastEnergy RadialPower.MatchingGreen RadialPower.SignedGreen
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem AreaTransport.cutoff_pullback {Ω : Set Plane} {a b : Plane}
    (Φ : AreaTransport Ω a b) (χ : Plane→ℝ)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω) :
    Continuous (fun x=>χ (Φ.map.symm x)) ∧
    HasCompactSupport (fun x=>χ (Φ.map.symm x)) ∧
    tsupport (fun x=>χ (Φ.map.symm x))⊆Ω := by
  refine ⟨hχ.comp Φ.map.symm.continuous,hc.comp_homeomorph Φ.map.symm,?_⟩
  intro x hx
  have hxx : Φ.map.symm x∈tsupport χ := by
    change x∈tsupport (χ ∘ Φ.map.symm) at hx
    rw [tsupport_comp_eq_preimage χ Φ.map.symm] at hx
    exact hx
  simpa only [Φ.map.apply_symm_apply] using Φ.mapsTo (hs hxx)

theorem localized_pair_integrable {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : Plane→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f g : Plane→ℝ} (hf : MemLp f ∞ (volume.restrict Ω))
    (hg' : MemLp g ∞ (volume.restrict Ω)) :
    IntegrableOn (fun x=>∫y in Ω,canonicalGreen hΩ hb hg (x,y)*(χ y*f y)*(χ x*g x)) Ω := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hχf := continuous_cutoff_mul_memLp hΩ hb χ hχ hf
  have hχg := continuous_cutoff_mul_memLp hΩ hb χ hχ hg'
  have hi := original_continuous_weight_integrable hΩ hb
    (boundedDirichletRep_spec hΩ hb hg _ hχf).1.continuousOn
    (memLp_one_iff_integrable.mp (hχg.mono_exponent le_top))
  apply hi.congr
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  rw [bounded_dirichlet_localized_representation hΩ hb hg χ hχ hc hs hf hχf (subset_closure hx)]
  exact (integral_mul_const (χ x*g x) _).symm

theorem transported_cutoff_inner_integral {Ω : Set Plane} {a b : Plane}
    (Φ : AreaTransport Ω a b) (K : Plane→Plane→ℝ) (χ f g : Plane→ℝ) (x : Plane) :
    (∫y in Ω,K (Φ.map x) y*(χ (Φ.map.symm y)*f (Φ.map.symm y))*
      (χ (Φ.map.symm (Φ.map x))*g (Φ.map.symm (Φ.map x))))=
    ∫y in Ω,K (Φ.map x) (Φ.map y)*(χ y*f y)*(χ x*g x) := by
  rw [←Φ.integral_comp_domain (fun y=>K (Φ.map x) y*
    (χ (Φ.map.symm y)*f (Φ.map.symm y))*
    (χ (Φ.map.symm (Φ.map x))*g (Φ.map.symm (Φ.map x))))]
  simp only [Φ.map.symm_apply_apply]

/-- The difference of two genuine localized pairings is the literal
integral of the moved Green kernel minus the original kernel. Both
integrability obligations are supplied by the actual localized inverse. -/
theorem cutoff_green_difference_integral {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) {a b : Plane}
    (Φ : AreaTransport Ω a b)
    (χ : Plane→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f g : Plane→ℝ} (hf : MemLp f ∞ (volume.restrict Ω))
    (hg' : MemLp g ∞ (volume.restrict Ω)) :
    (∫x in Ω,∫y in Ω,canonicalGreen hΩ hb hg (Φ.map x,Φ.map y)*(χ y*f y)*(χ x*g x))-
    (∫x in Ω,∫y in Ω,canonicalGreen hΩ hb hg (x,y)*(χ y*f y)*(χ x*g x))=
    ∫x in Ω,∫y in Ω,(canonicalGreen hΩ hb hg (Φ.map x,Φ.map y)-canonicalGreen hΩ hb hg (x,y))*
      (χ y*f y)*(χ x*g x) := by
  obtain ⟨hχΦ,hcΦ,hsΦ⟩ := Φ.cutoff_pullback χ hχ hc hs
  have hfΦ := hf.comp_measurePreserving Φ.inverse_preserves_domain
  have hgΦ := hg'.comp_measurePreserving Φ.inverse_preserves_domain
  have hi0 := localized_pair_integrable hΩ hb hg χ hχ hc hs hf hg'
  have hiΦ := localized_pair_integrable hΩ hb hg _ hχΦ hcΦ hsΦ hfΦ hgΦ
  have hi1 : IntegrableOn (fun x=>∫y in Ω,canonicalGreen hΩ hb hg (Φ.map x,Φ.map y)*
      (χ y*f y)*(χ x*g x)) Ω := by
    have hh := Φ.preserves_domain.integrable_comp_of_integrable hiΦ
    apply hh.congr
    filter_upwards [] with x
    exact transported_cutoff_inner_integral Φ (fun x y=>canonicalGreen hΩ hb hg (x,y)) χ f g x
  rw [←integral_sub hi1 hi0]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  have hy0 := (localized_canonicalGreen_integrable hΩ hb hg χ hχ hc hs hf
    (subset_closure hx)).mul_const (χ x*g x)
  have hyΦ := (localized_canonicalGreen_integrable hΩ hb hg _ hχΦ hcΦ hsΦ hfΦ
    (subset_closure (Φ.mapsTo hx))).mul_const (χ x*g x)
  have hy1 : IntegrableOn (fun y=>canonicalGreen hΩ hb hg (Φ.map x,Φ.map y)*
      (χ y*f y)*(χ x*g x)) Ω := by
    change Integrable _ (volume.restrict Ω)
    simpa only [Function.comp_def,Φ.map.symm_apply_apply] using
      Φ.preserves_domain.integrable_comp_of_integrable hyΦ
  rw [←integral_sub hy1 hy0]
  apply integral_congr_ae
  filter_upwards [] with y
  ring

theorem cutoff_transport_pairing_difference {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)]
    (r s t : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ s)] [Fact (1 ≤ t)] (hr : r≠∞)
    (hbound : ∃C : ℝ,∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s f‖≤C*‖linftyInclusion (volume.restrict Ω) r f‖)
    {a b : Plane} (Φ : AreaTransport Ω a b)
    (χ : Plane→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f g : Plane→ℝ} (hf : MemLp f ∞ (volume.restrict Ω))
    (hg' : MemLp g ∞ (volume.restrict Ω))
    (F G : Lp ℝ ∞ (volume.restrict Ω))
    (hF : F=ᵐ[volume.restrict Ω] fun x=>χ x*f x)
    (hG : G=ᵐ[volume.restrict Ω] fun x=>χ x*g x) :
    let T := greenLpOperator hΩ hb hg r s
    let FΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain F
    let GΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain G
    (∫x in Ω,T (linftyInclusion (volume.restrict Ω) r FΦ) x*
      linftyInclusion (volume.restrict Ω) t GΦ x)-
    (∫x in Ω,T (linftyInclusion (volume.restrict Ω) r F) x*
      linftyInclusion (volume.restrict Ω) t G x)=
    ∫x in Ω,∫y in Ω,(canonicalGreen hΩ hb hg (Φ.map x,Φ.map y)-canonicalGreen hΩ hb hg (x,y))*
      (χ y*f y)*(χ x*g x) := by
  dsimp only
  obtain ⟨hχΦ,hcΦ,hsΦ⟩ := Φ.cutoff_pullback χ hχ hc hs
  have hfΦ := hf.comp_measurePreserving Φ.inverse_preserves_domain
  have hFΦ := (Lp.coeFn_compMeasurePreserving F Φ.inverse_preserves_domain).trans
    (Φ.inverse_preserves_domain.quasiMeasurePreserving.ae_eq hF)
  have hGΦ := (Lp.coeFn_compMeasurePreserving G Φ.inverse_preserves_domain).trans
    (Φ.inverse_preserves_domain.quasiMeasurePreserving.ae_eq hG)
  rw [green_pairing_eq_localized_integral hΩ hb hg r s t hr hbound _ hχΦ hcΦ hsΦ _ _ hfΦ
    (continuous_cutoff_mul_memLp hΩ hb _ hχΦ hfΦ) _ _ hFΦ hGΦ,
    green_pairing_eq_localized_integral hΩ hb hg r s t hr hbound χ hχ hc hs f g hf
      (continuous_cutoff_mul_memLp hΩ hb χ hχ hf) F G hF hG]
  have he := Φ.double_integral_pullback (fun x y=>canonicalGreen hΩ hb hg (x,y))
    (fun x=>χ x*g x) (fun x=>χ x*f x)
  have he' : (∫x in Ω,∫y in Ω,canonicalGreen hΩ hb hg (x,y)*
      (χ (Φ.map.symm y)*f (Φ.map.symm y))*(χ (Φ.map.symm x)*g (Φ.map.symm x)))=
      ∫x in Ω,∫y in Ω,canonicalGreen hΩ hb hg (Φ.map x,Φ.map y)*(χ y*f y)*(χ x*g x) := by
    convert he using 1 <;> congr 1 <;> funext x <;> congr 1 <;> funext y <;> ring
  simp only [Function.comp_def]
  rw [he']
  exact cutoff_green_difference_integral hΩ hb hg Φ χ hχ hc hs hf hg'

end PlanarPDE.RobinMinimum
