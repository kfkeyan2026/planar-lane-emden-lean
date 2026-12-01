import LinearPhysicalSmallSlopePatch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Interior higher regularity uses a real flat chart above the reflecting
boundary. It follows from the original equation with no second-order input. -/
theorem original_interior_higher_patch_even (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] {Ω : Set E} (hΩ : IsOpen Ω)
    {x : E} (hx : x ∈ Ω) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ {f P : E → ℝ}, MemLp f 2 (volume.restrict Ω) →
        MemLp f (2*n : ℕ) (volume.restrict Ω) → ProjectionWeak.IsH01Poisson Ω f P →
        ∀ w : DeGiorgi.MemW1pWitness 2 P Ω, WitnessAtExponent (2*n : ℕ) w →
          ∃ wP : DeGiorgi.MemW1pWitness 2 P (Ω ∩ U),SecondWitnessAtExponent (2*n : ℕ) wP := by
  obtain ⟨δ,hδ,_,hpatch⟩ := physical_small_slope_poisson_patch_even n hn
  let c : E := coordinatesToPlane (0,1)
  let e := LinearIsometryEquiv.refl ℝ E
  let a := x-c
  let T := Rigid.chart e a
  let S := T ⁻¹' Ω
  have hTc : T c = x := by change c+(x-c)=x; abel
  have hS : IsOpen S := hΩ.preimage T.continuous
  have hhalf : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  have hcS : c ∈ S ∩ HP :=
    ⟨by change T c ∈ Ω; rwa [hTc],by norm_num [c,coordinatesToPlane]⟩
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp (hS.inter hhalf) c hcS
  have hzero : ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hzc : HasCompactSupport (fun _ : ℝ => (0 : ℝ)) := by simp [HasCompactSupport]
  have hTzero : orientedGraphChart e a (hzero.of_le (by norm_num)) = T := by
    apply Homeomorph.ext
    intro y
    change Rigid.chart e a (euclideanGraphLift (fun _ => 0) y) = T y
    rw [euclideanGraphLift_zero]
    rfl
  have hdom : ∀ y ∈ ball c R,orientedGraphChart e a (hzero.of_le (by norm_num)) y ∈ Ω ↔ y ∈ HP := by
    rw [hTzero]
    intro y hy
    exact iff_of_true (hball hy).1 (hball hy).2
  obtain ⟨U,hU,hcU,hu⟩ := hpatch e a hΩ hzero hzc
    (by intro t; simpa only [deriv_const,abs_zero] using hδ.le) hR hdom
  exact ⟨U,hU,by simpa only [hTzero,hTc] using hcU,hu⟩

end RadialPower.ProjectedLinear
