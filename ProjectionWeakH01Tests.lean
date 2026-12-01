import ProjectionWeakPoissonWellPosed

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section

namespace RadialPower.ProjectionWeak

theorem scalar_L2_pairing {Ω : Set Plane} {f g : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ = ∫ x in Ω, f x*g x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf,MemLp.coeFn_toLp hg] with x hfx hgx
  simp [hfx,hgx,RCLike.inner_apply,mul_comm]

/-- Simultaneous function and gradient density extends a genuine L2-forcing
identity from compact smooth tests to every H01 test. -/
theorem l2_forcing_extends_to_h01 {Ω : Set Plane} (hΩ : IsOpen Ω)
    (A : DeGiorgi.EllipticCoeff 2 Ω) {f u : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (htest : ∀ {φ : Plane → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ),
      DeGiorgi.bilinFormOfCoeff A hu (DeGiorgi.smoothTestWitness hΩ hφ) =
        ∫ x in Ω, f x*φ x) :
    ∀ (v : Plane → ℝ), DeGiorgi.MemH01 v Ω →
      ∀ (hv : DeGiorgi.MemW1pWitness 2 v Ω),
        DeGiorgi.bilinFormOfCoeff A hu hv = ∫ x in Ω, f x*v x := by
  intro v hv0 hv
  obtain ⟨hv_mem,hvw,φ,hφ_smooth,hφ_cpt,hφ_sub,hφ_fun,hφ_grad⟩ := hv0
  let hφtest : ∀ n : ℕ, DeGiorgi.IsSmoothTestOn Ω (φ n) :=
    fun n => ⟨hφ_smooth n,hφ_cpt n,hφ_sub n⟩
  let hφw : ∀ n : ℕ, DeGiorgi.MemW1pWitness 2 (φ n) Ω :=
    fun n => DeGiorgi.smoothTestWitness hΩ (hφtest n)
  have hfun : Tendsto (fun n => (hφw n).memLp.toLp (φ n))
      atTop (𝓝 (hv_mem.1.toLp v)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := φ)
      (f_ℒp := fun n => (hφw n).memLp)
      (f_lim := v) (f_lim_ℒp := hv_mem.1)).2 hφ_fun
  have hgradvec : Tendsto
      (fun n => eLpNorm (fun x => (hφw n).weakGrad x-hvw.weakGrad x) 2 (volume.restrict Ω))
      atTop (𝓝 0) := by
    apply DeGiorgi.tendsto_eLpNorm_vector_of_componentwise
    · intro n i
      exact ((hφw n).weakGrad_component_memLp i).sub (hvw.weakGrad_component_memLp i)
    · intro i
      simpa only [hφw,DeGiorgi.smoothTestWitness,DeGiorgi.smoothGradField,PiLp.toLp_apply]
        using hφ_grad i
  have hgrad : Tendsto (fun n => DeGiorgi.gradLpOfWitness (hφw n))
      atTop (𝓝 (DeGiorgi.gradLpOfWitness hvw)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := fun n => (hφw n).weakGrad)
      (f_ℒp := fun n => (hφw n).weakGrad_memLp)
      (f_lim := hvw.weakGrad) (f_lim_ℒp := hvw.weakGrad_memLp)).2 hgradvec
  have hleft : Tendsto
      (fun n => DeGiorgi.bilinFormOfCoeff A hu (hφw n)) atTop
      (𝓝 (DeGiorgi.bilinFormOfCoeff A hu hvw)) := by
    have hh := tendsto_const_nhds.inner (𝕜 := ℝ) hgrad
      (x := DeGiorgi.coeffMulLpL A (DeGiorgi.gradLpOfWitness hu))
    simpa only [DeGiorgi.coeffMulLpL_inner_gradLpOfWitness_eq_bilinFormOfCoeff] using hh
  have hright : Tendsto (fun n => ∫ x in Ω, f x*φ n x) atTop
      (𝓝 (∫ x in Ω, f x*v x)) := by
    have hh := tendsto_const_nhds.inner (𝕜 := ℝ) hfun (x := hf.toLp f)
    simpa only [scalar_L2_pairing] using hh
  have he : ∀ n, DeGiorgi.bilinFormOfCoeff A hu (hφw n) = ∫ x in Ω, f x*φ n x :=
    fun n => htest (hφtest n)
  have hlimit := tendsto_nhds_unique hleft (hright.congr (fun n => (he n).symm))
  exact (DeGiorgi.bilinFormOfCoeff_eq_right hΩ A hu hv hvw).trans hlimit

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.l2_forcing_extends_to_h01
