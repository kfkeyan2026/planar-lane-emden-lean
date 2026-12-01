import ProjectionWeakH01Tests
import ProjectionWeakEnergy
import ProjectionSobolevNorm
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace

namespace RadialPower.ProjectionWeak

open RadialPower.ProjectionBoundaryRegularity

theorem l2Size_weakGrad_coordinate_le
    {Ω : Set Plane} {u : Plane → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (i : Fin 2) :
    l2Size Ω (fun x => w.weakGrad x i) ≤
      ‖DeGiorgi.gradLpOfWitness w‖ := by
  have hcoordinate : ∀ x, ‖w.weakGrad x i‖ ≤ ‖w.weakGrad x‖ := by
    intro x
    exact PiLp.norm_apply_le (w.weakGrad x) i
  have hnorm :
      eLpNorm (fun x => w.weakGrad x i) 2 (volume.restrict Ω) ≤
        eLpNorm w.weakGrad 2 (volume.restrict Ω) :=
    eLpNorm_mono_ae (Filter.Eventually.of_forall hcoordinate)
  have hcoordinate_top :
      eLpNorm (fun x => w.weakGrad x i) 2 (volume.restrict Ω) ≠ ⊤ :=
    (w.weakGrad_component_memLp i).eLpNorm_lt_top.ne
  have hgradient_top :
      eLpNorm w.weakGrad 2 (volume.restrict Ω) ≠ ⊤ :=
    w.weakGrad_memLp.eLpNorm_lt_top.ne
  have hreal :=
    (ENNReal.toReal_le_toReal hcoordinate_top hgradient_top).2 hnorm
  simpa only [l2Size, DeGiorgi.gradLpOfWitness, Lp.norm_toLp] using hreal

/-- On a bounded open set, one constant controls every actual H01 function
and the full W12 size associated with any of its Sobolev witnesses. -/
theorem exists_h01_poincare_and_w12_bound
    {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Plane → ℝ), DeGiorgi.MemH01 u Ω →
        ∀ (w : DeGiorgi.MemW1pWitness 2 u Ω),
          l2Size Ω u ≤ C * ‖DeGiorgi.gradLpOfWitness w‖ ∧
          w12Size w ≤ (C + 2) * ‖DeGiorgi.gradLpOfWitness w‖ := by
  obtain ⟨Cp, hCp_top, hPoinc⟩ :=
    DeGiorgi.smoothCompactSupport_L2_bound_on_bounded_ge_two
      (by norm_num : 2 ≤ (2 : ℕ)) hΩb
  refine ⟨1 + Cp.toReal, by positivity, ?_⟩
  intro u hu w
  let μ : Measure Plane := volume.restrict Ω
  obtain ⟨hu_mem, hw0, φ, hφ_smooth, hφ_cpt, hφ_sub, hφ_fun, hφ_grad⟩ := hu
  let hφtest : ∀ n : ℕ, DeGiorgi.IsSmoothTestOn Ω (φ n) :=
    fun n => ⟨hφ_smooth n, hφ_cpt n, hφ_sub n⟩
  let hφw : ∀ n : ℕ, DeGiorgi.MemW1pWitness 2 (φ n) Ω :=
    fun n => DeGiorgi.smoothTestWitness hΩ (hφtest n)
  have hfun :
      Tendsto (fun n => (hφw n).memLp.toLp (φ n))
        atTop (𝓝 (hu_mem.1.toLp u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := φ)
      (f_ℒp := fun n => (hφw n).memLp)
      (f_lim := u) (f_lim_ℒp := hu_mem.1)).2 hφ_fun
  have hgradvec :
      Tendsto
        (fun n =>
          eLpNorm (fun x => (hφw n).weakGrad x - hw0.weakGrad x) 2 μ)
        atTop (𝓝 0) := by
    apply DeGiorgi.tendsto_eLpNorm_vector_of_componentwise
    · intro n i
      exact ((hφw n).weakGrad_component_memLp i).sub
        (hw0.weakGrad_component_memLp i)
    · intro i
      simpa only [hφw, DeGiorgi.smoothTestWitness,
        DeGiorgi.smoothGradField, PiLp.toLp_apply] using hφ_grad i
  have hgrad :
      Tendsto (fun n => DeGiorgi.gradLpOfWitness (hφw n))
        atTop (𝓝 (DeGiorgi.gradLpOfWitness hw0)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (f := fun n => (hφw n).weakGrad)
      (f_ℒp := fun n => (hφw n).weakGrad_memLp)
      (f_lim := hw0.weakGrad)
      (f_lim_ℒp := hw0.weakGrad_memLp)).2 hgradvec
  have htest_bound :
      ∀ n, ‖(hφw n).memLp.toLp (φ n)‖ ≤
        Cp.toReal * ‖DeGiorgi.gradLpOfWitness (hφw n)‖ := by
    intro n
    have hgradNorm_memLp :
        MemLp (DeGiorgi.smoothGradNorm (φ n)) 2 μ := by
      exact MemLp.ae_eq
        (Filter.Eventually.of_forall fun x => by
          change ‖DeGiorgi.smoothGradField (φ n) x‖ =
            DeGiorgi.smoothGradNorm (φ n) x
          exact DeGiorgi.norm_smoothGradField_eq_smoothGradNorm)
        ((hφw n).weakGrad_memLp.norm)
    have hP :
        eLpNorm (φ n) 2 μ ≤
          Cp * eLpNorm (DeGiorgi.smoothGradNorm (φ n)) 2 μ := by
      simpa [μ] using
        hPoinc (hφ_smooth n) (hφ_cpt n) (hφ_sub n)
    have hleft_top : eLpNorm (φ n) 2 μ ≠ ⊤ :=
      (hφw n).memLp.eLpNorm_lt_top.ne
    have hright_top :
        Cp * eLpNorm (DeGiorgi.smoothGradNorm (φ n)) 2 μ ≠ ⊤ :=
      (ENNReal.mul_lt_top hCp_top hgradNorm_memLp.eLpNorm_lt_top).ne
    have hreal :=
      (ENNReal.toReal_le_toReal hleft_top hright_top).2 hP
    have hgradNorm_eq :
        eLpNorm (hφw n).weakGrad 2 μ =
          eLpNorm (DeGiorgi.smoothGradNorm (φ n)) 2 μ := by
      calc
        eLpNorm (hφw n).weakGrad 2 μ =
            eLpNorm (fun x => ‖(hφw n).weakGrad x‖) 2 μ :=
          (eLpNorm_norm (μ := μ) (p := (2 : ENNReal))
            (hφw n).weakGrad).symm
        _ = eLpNorm (DeGiorgi.smoothGradNorm (φ n)) 2 μ := by
          apply eLpNorm_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            change ‖DeGiorgi.smoothGradField (φ n) x‖ =
              DeGiorgi.smoothGradNorm (φ n) x
            exact DeGiorgi.norm_smoothGradField_eq_smoothGradNorm
    rw [ENNReal.toReal_mul] at hreal
    simp only [DeGiorgi.gradLpOfWitness, Lp.norm_toLp]
    change (eLpNorm (φ n) 2 μ).toReal ≤
      Cp.toReal * (eLpNorm (hφw n).weakGrad 2 μ).toReal
    rw [hgradNorm_eq]
    exact hreal
  have hlimit :
      ‖hu_mem.1.toLp u‖ ≤
        Cp.toReal * ‖DeGiorgi.gradLpOfWitness hw0‖ :=
    le_of_tendsto_of_tendsto hfun.norm
      (tendsto_const_nhds.mul hgrad.norm)
      (Filter.Eventually.of_forall htest_bound)
  have hgrad_ae :
      hw0.weakGrad =ᵐ[volume.restrict Ω] w.weakGrad :=
    DeGiorgi.MemW1pWitness.ae_eq hΩ hw0 w
  have hgrad_eq :
      DeGiorgi.gradLpOfWitness hw0 = DeGiorgi.gradLpOfWitness w := by
    simpa only [DeGiorgi.gradLpOfWitness] using
      MemLp.toLp_congr hw0.weakGrad_memLp w.weakGrad_memLp hgrad_ae
  have hscalar_cp :
      l2Size Ω u ≤ Cp.toReal * ‖DeGiorgi.gradLpOfWitness w‖ := by
    simpa only [l2Size, Lp.norm_toLp, hgrad_eq] using hlimit
  have hscalar :
      l2Size Ω u ≤ (1 + Cp.toReal) * ‖DeGiorgi.gradLpOfWitness w‖ := by
    calc
      l2Size Ω u ≤ Cp.toReal * ‖DeGiorgi.gradLpOfWitness w‖ := hscalar_cp
      _ ≤ (1 + Cp.toReal) * ‖DeGiorgi.gradLpOfWitness w‖ :=
        mul_le_mul_of_nonneg_right (by linarith)
          (norm_nonneg _)
  refine ⟨hscalar, ?_⟩
  have hsum :
      (∑ i : Fin 2, l2Size Ω (fun x => w.weakGrad x i)) ≤
        2 * ‖DeGiorgi.gradLpOfWitness w‖ := by
    calc
      (∑ i : Fin 2, l2Size Ω (fun x => w.weakGrad x i)) ≤
          ∑ _i : Fin 2, ‖DeGiorgi.gradLpOfWitness w‖ :=
        Finset.sum_le_sum fun i _ => l2Size_weakGrad_coordinate_le w i
      _ = 2 * ‖DeGiorgi.gradLpOfWitness w‖ := by simp
  unfold w12Size
  calc
    l2Size Ω u + (∑ i : Fin 2, l2Size Ω (fun x => w.weakGrad x i)) ≤
        (1 + Cp.toReal) * ‖DeGiorgi.gradLpOfWitness w‖ +
          2 * ‖DeGiorgi.gradLpOfWitness w‖ :=
      add_le_add hscalar hsum
    _ = (1 + Cp.toReal + 2) * ‖DeGiorgi.gradLpOfWitness w‖ := by ring

theorem exists_h01_poincare_bound
    {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Plane → ℝ), DeGiorgi.MemH01 u Ω →
        ∀ (w : DeGiorgi.MemW1pWitness 2 u Ω),
          l2Size Ω u ≤ C * ‖DeGiorgi.gradLpOfWitness w‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_h01_poincare_and_w12_bound hΩ hΩb
  exact ⟨C, hC, fun u hu w => (hbound u hu w).1⟩

theorem exists_h01_w12_bound
    {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (u : Plane → ℝ), DeGiorgi.MemH01 u Ω →
        ∀ (w : DeGiorgi.MemW1pWitness 2 u Ω),
          w12Size w ≤ D * ‖DeGiorgi.gradLpOfWitness w‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_h01_poincare_and_w12_bound hΩ hΩb
  refine ⟨C + 2, by linarith, ?_⟩
  exact fun u hu w => (hbound u hu w).2

end RadialPower.ProjectionWeak
