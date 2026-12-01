import ProjectionCutoffWeakCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

def h01ZeroWitness {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    DeGiorgi.MemW1pWitness 2 (Ω.indicator u) univ := by
  let wn : DeGiorgi.MemW1pWitness (ENNReal.ofReal (2 : ℝ)) u Ω := {
    memLp := by simpa using w.memLp
    weakGrad := w.weakGrad
    weakGrad_component_memLp := fun i => by simpa using w.weakGrad_component_memLp i
    isWeakGrad := w.isWeakGrad }
  let we := DeGiorgi.zeroExtendMemW1pWitnessP hΩ (by norm_num : (1 : ℝ) < 2)
    (by simpa using hu) wn
  exact {
    memLp := by simpa using we.memLp
    weakGrad := we.weakGrad
    weakGrad_component_memLp := fun i => by simpa using we.weakGrad_component_memLp i
    isWeakGrad := we.isWeakGrad }

theorem h01ZeroWitness_gradient {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (x : EuclideanPlane) :
    (h01ZeroWitness hΩ hu w).weakGrad x = Ω.indicator w.weakGrad x := by
  ext i
  change Ω.indicator (fun y => w.weakGrad y i) x = (Ω.indicator w.weakGrad x) i
  by_cases hx : x ∈ Ω <;> simp [hx]

def cutoffZeroWitness {Ω T : Set EuclideanPlane} (hΩ : IsOpen Ω) (hT : IsOpen T)
    {u η : EuclideanPlane → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb : ∀ x, |η x| ≤ C₀) (hdb : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    DeGiorgi.MemW1pWitness 2 (fun x => η x*Ω.indicator u x) T :=
  ((h01ZeroWitness hΩ hu w).mulSmoothBoundedP (by norm_num) isOpen_univ
    hη hC₀ hC₁ hb hdb).restrict hT (subset_univ T)

theorem cutoffZeroWitness_gradient {Ω T : Set EuclideanPlane} (hΩ : IsOpen Ω) (hT : IsOpen T)
    {u η : EuclideanPlane → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb : ∀ x, |η x| ≤ C₀) (hdb : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) (x : EuclideanPlane) :
    (cutoffZeroWitness hΩ hT hu w hη hC₀ hC₁ hb hdb).weakGrad x =
      η x • Ω.indicator w.weakGrad x + Ω.indicator u x • DeGiorgi.smoothGradField η x := by
  dsimp only [cutoffZeroWitness,DeGiorgi.MemW1pWitness.restrict,
    DeGiorgi.MemW1pWitness.mulSmoothBoundedP]
  rw [h01ZeroWitness_gradient]
  congr 1
  ext i
  change fderiv ℝ η x (EuclideanSpace.single i 1)*Ω.indicator u x =
    Ω.indicator u x*fderiv ℝ η x (EuclideanSpace.single i 1)
  ring

theorem continuous_smoothGradField {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ 1 η) :
    Continuous (DeGiorgi.smoothGradField η) := by
  change Continuous ((WithLp.toLp 2) ∘ (fun x i => fderiv ℝ η x (EuclideanSpace.single i 1)))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  exact (hη.continuous_fderiv (by simp)).clm_apply continuous_const

theorem compact_smoothGradField {η : EuclideanPlane → ℝ} (hc : HasCompactSupport η) :
    HasCompactSupport (DeGiorgi.smoothGradField η) := by
  change HasCompactSupport ((fun L : EuclideanPlane →L[ℝ] ℝ =>
    WithLp.toLp 2 (fun i => L (EuclideanSpace.single i 1))) ∘ fderiv ℝ η)
  apply (hc.fderiv ℝ).comp_left
  ext i
  simp

theorem compact_smooth_cutoff_bounds {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hc : HasCompactSupport η) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ x, |η x| ≤ C₀) ∧ (∀ x, ‖fderiv ℝ η x‖ ≤ C₁) ∧
      (∀ x, ‖DeGiorgi.smoothGradField η x‖ ≤ C₂) := by
  obtain ⟨C₀,hC₀⟩ := (hc.isCompact_range hη.continuous).exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨C₁,hC₁⟩ := ((hc.fderiv ℝ).isCompact_range (hη.continuous_fderiv (by simp))).exists_bound_of_continuousOn
    continuous_id.continuousOn
  obtain ⟨C₂,hC₂⟩ := ((compact_smoothGradField hc).isCompact_range
    (continuous_smoothGradField (hη.of_le (by norm_cast)))).exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max C₀ 0,max C₁ 0,max C₂ 0,le_max_right _ _,le_max_right _ _,le_max_right _ _,?_,?_,?_⟩
  · intro x
    have hb : |η x| ≤ C₀ := by simpa only [id_eq,Real.norm_eq_abs] using hC₀ (η x) ⟨x,rfl⟩
    exact hb.trans (le_max_left _ _)
  · intro x
    exact (hC₁ (fderiv ℝ η x) ⟨x,rfl⟩).trans (le_max_left _ _)
  · intro x
    exact (hC₂ (DeGiorgi.smoothGradField η x) ⟨x,rfl⟩).trans (le_max_left _ _)

end RadialPower.ProjectionBoundaryGeometry
