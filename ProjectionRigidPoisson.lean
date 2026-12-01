import ProjectionRigidSobolev
import ProjectionWeakVariationalPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry.Rigid
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem chart_symm_eq (e : V ≃ₗᵢ[ℝ] V) (a : V) :
    (chart e a).symm = chart e.symm (-(e.symm a)) := by
  ext x
  simp [sub_eq_add_neg]

/-- Actual H01 Dirichlet Poisson equations are invariant under every
orthogonal rotation/reflection and translation. This preserves all H01 tests,
arbitrary genuine gradient witnesses, and the actual source integrability. -/
theorem isH01Poisson_comp_chart (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω : Set V} (hΩ : IsOpen Ω) {f P : V → ℝ}
    (hP : RadialPower.ProjectionWeak.IsH01Poisson Ω f P) :
    RadialPower.ProjectionWeak.IsH01Poisson ((chart e a) ⁻¹' Ω)
      (f ∘ chart e a) (P ∘ chart e a) := by
  let F := chart e a
  let S := F ⁻¹' Ω
  have hS : IsOpen S := hΩ.preimage F.continuous
  refine ⟨memH01_comp_chart e a hΩ hP.1,?_⟩
  intro hv φ hφ hφw
  let ψ := φ ∘ F.symm
  have hinv : F.symm ⁻¹' S = Ω := by ext y; simp [S,F]
  have hψ01 : DeGiorgi.MemH01 ψ Ω := by
    have hh := memH01_comp_chart e.symm (-(e.symm a)) hS hφ
    rw [← chart_symm_eq] at hh
    change DeGiorgi.MemH01 ψ (F.symm ⁻¹' S) at hh
    rwa [hinv] at hh
  obtain ⟨_,wP,_,_,_,_,_,_⟩ := hP.1
  have hψsave := hψ01
  obtain ⟨_,wψ,_,_,_,_,_,_⟩ := hψsave
  have hcomp : ψ ∘ F = φ := by ext x; simp [ψ]
  have hPg : hv.weakGrad =ᵐ[volume.restrict S]
      (fun x => e.symm (wP.weakGrad (F x))) := by
    have hh (i : Fin 2) : (fun x => hv.weakGrad x i) =ᵐ[volume.restrict S]
        (fun x => e.symm (wP.weakGrad (F x)) i) :=
      (hv.isWeakGrad i).ae_eq hS ((pullbackWitness e a wP).isWeakGrad i)
        ((hv.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
        (((pullbackWitness e a wP).weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    filter_upwards [ae_all_iff.mpr hh] with x hx
    exact PiLp.ext (fun i => hx i)
  have hψweak : DeGiorgi.HasWeakGrad (fun x => e.symm (wψ.weakGrad (F x))) φ S := by
    have hh := (pullbackWitness e a wψ).isWeakGrad
    change DeGiorgi.HasWeakGrad (fun x => e.symm (wψ.weakGrad (F x))) (ψ ∘ F) S at hh
    rwa [hcomp] at hh
  have hφg : hφw.weakGrad =ᵐ[volume.restrict S]
      (fun x => e.symm (wψ.weakGrad (F x))) := by
    have hh (i : Fin 2) : (fun x => hφw.weakGrad x i) =ᵐ[volume.restrict S]
        (fun x => e.symm (wψ.weakGrad (F x)) i) :=
      (hφw.isWeakGrad i).ae_eq hS (hψweak i)
        ((hφw.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
        (((pullbackWitness e a wψ).weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    filter_upwards [ae_all_iff.mpr hh] with x hx
    exact PiLp.ext (fun i => hx i)
  have horig := hP.2 wP ψ hψ01 wψ
  have hm := chart_restrict_measurePreserving e a Ω
  have htest (x : V) : ψ (F x) = φ x := by simp [ψ]
  refine ⟨?_,?_⟩
  · have hi := hm.integrable_comp_of_integrable horig.1
    change Integrable (fun x => f (F x)*ψ (F x)) (volume.restrict S) at hi
    change Integrable (fun x => f (F x)*φ x) (volume.restrict S)
    simpa only [htest] using hi
  · calc
      (∫ x in S, ⟪hv.weakGrad x,hφw.weakGrad x⟫_ℝ) =
          ∫ x in S, ⟪wP.weakGrad (F x),wψ.weakGrad (F x)⟫_ℝ := by
            apply integral_congr_ae
            filter_upwards [hPg,hφg] with x hx hy
            rw [hx,hy,e.symm.inner_map_map]
      _ = ∫ x in Ω, ⟪wP.weakGrad x,wψ.weakGrad x⟫_ℝ :=
        hm.integral_comp F.measurableEmbedding (fun x => ⟪wP.weakGrad x,wψ.weakGrad x⟫_ℝ)
      _ = ∫ x in Ω, f x*ψ x := horig.2
      _ = ∫ x in S, f (F x)*ψ (F x) := (hm.integral_comp F.measurableEmbedding (fun x => f x*ψ x)).symm
      _ = ∫ x in S, (f ∘ F) x*φ x := by simp_rw [htest,Function.comp_def]

end RadialPower.ProjectionBoundaryGeometry.Rigid
