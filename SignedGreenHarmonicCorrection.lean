import SignedGreenDomainNewton

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open RadialPower.ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Subtracting the actual weak harmonic correction preserves the real
forcing equation and produces genuine H01 zero trace. C2 data is unnecessary. -/
theorem isH01Poisson_of_C1_harmonic_correction {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f N H : E → ℝ} (hN : ContDiff ℝ 1 N)
    (hforce : ∀ (wN : DeGiorgi.MemW1pWitness 2 N Ω) (v : E → ℝ), DeGiorgi.MemH01 v Ω →
      ∀ wv : DeGiorgi.MemW1pWitness 2 v Ω,
        IntegrableOn (fun x=>f x*v x) Ω ∧
        (∫ x in Ω,⟪wN.weakGrad x,wv.weakGrad x⟫_ℝ)=∫ x in Ω,f x*v x)
    (hH : IsWeakHarmonic Ω H) (htrace : DeGiorgi.MemH01 (fun x=>H x-N x) Ω) :
    IsH01Poisson Ω f (fun x=>N x-H x) := by
  refine ⟨?_,?_⟩
  · simpa only [neg_mul,one_mul,neg_sub] using htrace.smul (-1)
  intro wP v hv wv
  let wN := contDiffWitness hΩ hΩb hN
  let wH := DeGiorgi.MemW1p.someWitness hH.1
  let wsum := wN.add (wH.smul (-1))
  let wsub : DeGiorgi.MemW1pWitness 2 (fun x=>N x-H x) Ω := {
    memLp := by simpa only [neg_mul,one_mul,sub_eq_add_neg] using wsum.memLp
    weakGrad := wsum.weakGrad
    weakGrad_component_memLp := wsum.weakGrad_component_memLp
    isWeakGrad := by simpa only [neg_mul,one_mul,sub_eq_add_neg] using wsum.isWeakGrad }
  obtain ⟨hi,he⟩ := hforce wN v hv wv
  refine ⟨hi,?_⟩
  have hzero : DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) wH wv=0 := by
    rw [identityCoeff_bilinear]
    exact hH.2 wH v hv wv
  calc
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) wP wv := (identityCoeff_bilinear wP wv).symm
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) wsub wv :=
      DeGiorgi.bilinFormOfCoeff_eq_left hΩ _ wP wsub wv
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) wsum wv := rfl
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) wN wv+
        (-1)*DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) wH wv := by
      rw [DeGiorgi.bilinFormOfCoeff_add_left,DeGiorgi.bilinFormOfCoeff_smul_left]
    _ = _ := by rw [hzero,identityCoeff_bilinear,he]; ring

/-- A bounded measurable right-hand side on the original domain has an
actual, a.e.-unique zero-trace weak solution obtained from the genuine Newton
potential and its actual harmonic correction. The Newton C1 bound is uniform;
no C1 bound for the harmonic correction is asserted here. -/
theorem domain_bounded_weak_dirichlet {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) :
    ∃ C : ℝ,0<C ∧ ∀ (f : E → ℝ), AEStronglyMeasurable f (volume.restrict Ω) →
      ∀ M : ℝ,0≤M → (∀ᵐ x ∂volume.restrict Ω,|f x|≤M) →
      ∃ N H : E → ℝ, ContDiff ℝ 1 N ∧
        (∀ x,|N x|+‖fderiv ℝ N x‖≤C*M) ∧
        IsWeakHarmonic Ω H ∧ DeGiorgi.MemH01 (fun x=>H x-N x) Ω ∧
        IsH01Poisson Ω f (fun x=>N x-H x) ∧
        ∀ P : E → ℝ,IsH01Poisson Ω f P →
          P =ᵐ[volume.restrict Ω] (fun x=>N x-H x) := by
  obtain ⟨R,hR,hΩR⟩ := hΩb.subset_closedBall_lt 0 (0:E)
  obtain ⟨C,hC,hmain⟩ := domain_bounded_newton_C1_holder hΩ hR hΩR
    (by norm_num : (0:ℝ)<3/4) (by norm_num : (3/4:ℝ)<1)
  refine ⟨C,hC,?_⟩
  intro f hf M hM hb
  obtain ⟨N,hN,_he,hB,_hHol,hforce⟩ := hmain f hf M hM hb
  obtain ⟨H,hH,htrace,_hu⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hΩb hN
  have hP := isH01Poisson_of_C1_harmonic_correction hΩ hΩb hN hforce hH htrace
  exact ⟨N,H,hN,hB,hH,htrace,hP,fun P hp=>hp.ae_unique hΩ hΩb hP⟩

end RadialPower.SignedGreen
