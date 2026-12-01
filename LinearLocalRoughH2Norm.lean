import LinearLocalRoughH2
import ProjectionNestedQuantitativeH2
import ProjectionGraphInitialNorm
import ProjectionPoissonEnergyNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The cutoff source norm comes from the original L2 datum, including when
the datum has no regularity outside the original domain. -/
theorem compact_graph_cutoff_source_l2Size_uniform {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) {η : E → ℝ}
    (hη : Continuous η) (hcη : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω T : Set E) (_hΩ : IsOpen Ω)
      (_hT : MeasurableSet T) (_hs : tsupport η ∩ T ⊆ euclideanGraphLift χ ⁻¹' Ω)
      (f : E → ℝ), MemLp f 2 (volume.restrict Ω) →
      MemLp (fun x => η x * f (euclideanGraphLift χ x)) 2 (volume.restrict T) ∧
      l2Size T (fun x => η x * f (euclideanGraphLift χ x)) ≤ C*l2Size Ω f := by
  obtain ⟨C,hC,hCb⟩ := compactContinuous_multiplier_uniform_l2Size_le hη hcη
  refine ⟨C,hC,?_⟩
  intro Ω T hΩ hT hs f hf
  let S := euclideanGraphLift χ ⁻¹' Ω
  have hS : IsOpen S := hΩ.preimage (euclideanGraphLift_contDiff hχ).continuous
  have hp : MemLp (f ∘ euclideanGraphLift χ) 2 (volume.restrict S) :=
    hf.comp_measurePreserving (euclideanGraphLift_restrict_measurePreserving hχ hΩ.measurableSet)
  have hz : MemLp (S.indicator (f ∘ euclideanGraphLift χ)) 2 volume :=
    (memLp_indicator_iff_restrict hS.measurableSet).mpr hp
  have hzT : MemLp (S.indicator (f ∘ euclideanGraphLift χ)) 2 (volume.restrict T) :=
    hz.mono_measure Measure.restrict_le_self
  obtain ⟨hm,hmb⟩ := hCb T _ hzT
  have he : (fun x => η x * S.indicator (f ∘ euclideanGraphLift χ) x)
      =ᵐ[volume.restrict T] (fun x => η x * f (euclideanGraphLift χ x)) := by
    filter_upwards [ae_restrict_mem hT] with x hx
    by_cases hn : η x = 0
    · simp [hn]
    · rw [indicator_of_mem (hs ⟨subset_tsupport _ hn,hx⟩)]
      rfl
  have hzz : l2Size T (S.indicator (f ∘ euclideanGraphLift χ)) ≤ l2Size Ω f := by
    have hzu : MemLp (S.indicator (f ∘ euclideanGraphLift χ)) 2
        (volume.restrict (univ : Set E)) := by simpa using hz
    apply (l2Size_restrict_le (subset_univ T) hzu).trans_eq
    rw [zero_extension_l2Size_eq hS, graph_pullback_l2Size_eq hχ hΩ hf]
  refine ⟨hm.ae_eq he,?_⟩
  rw [← l2Size_congr_ae he]
  exact hmb.trans (mul_le_mul_of_nonneg_left hzz hC.le)

/-- On a fixed graph patch, genuine rough-data H2 has a constant chosen
before the source and solution; the right side is the original L2 norm. -/
theorem local_graph_uniform_rough_H2_norm {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ)
    {c0 : E} {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ x ∈ ball c0 R, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) :
    ∃ r > 0, r < R ∧ ∃ η : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ ball c0 R ∧
      EqOn η (fun _ => 1) (ball c0 r) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ f P : E → ℝ, MemLp f 2 (volume.restrict Ω) → ProjectionWeak.IsH01Poisson Ω f P →
        LocalizedGraphPoisson Ω HalfPlane χ η f P ∧
        EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x)
          (P ∘ euclideanGraphLift χ) (ball c0 r ∩ HalfPlane) ∧
        ∃ wv : DeGiorgi.MemW1pWitness 2
          (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
          (∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv.weakGrad x j) HalfPlane) ∧
          ∀ wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane,
            w22Size wv wd ≤ C*l2Size Ω f := by
  let β : ContDiffBump c0 := ⟨R/4,R/2,by positivity,by linarith⟩
  let η : ContDiffBump c0 := ⟨R/16,R/8,by positivity,by linarith⟩
  let D := ball c0 (R/4) ∩ HalfPlane
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hD : IsOpen D := isOpen_ball.inter hT
  have hηs : tsupport η ⊆ ball c0 (R/4) := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (show η.rOut < R/4 by change R/8 < R/4; linarith)
  have hηR : tsupport η ⊆ ball c0 R :=
    hηs.trans (ball_subset_ball (by linarith))
  have hDS : D ⊆ euclideanGraphLift χ ⁻¹' Ω := fun x hx =>
    (hlocal x (ball_subset_ball (by linarith) hx.1)).mpr hx.2
  have hβ1 : EqOn (β : E → ℝ) (fun _ => 1) (ball c0 (R/4)) :=
    fun _ hx => β.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hη1 : EqOn (η : E → ℝ) (fun _ => 1) (ball c0 (R/16)) :=
    fun _ hx => η.one_of_mem_closedBall (ball_subset_closedBall hx)
  obtain ⟨A,hA,hAb⟩ := compact_graph_initial_uniform_w12Size_le
    (hχ.of_le (by norm_num)) hχc (β.contDiff.of_le (by norm_cast)) β.hasCompactSupport
  obtain ⟨B,hB,hBb⟩ := compact_graph_cutoff_source_l2Size_uniform
    (hχ.of_le (by norm_num)) η.continuous η.hasCompactSupport
  obtain ⟨K,hK,hKb⟩ := localized_graph_poisson_H2_uniform_norm
    (hχ.of_le (by norm_num)) hχc (η.contDiff.of_le (by norm_cast)) η.hasCompactSupport
  obtain ⟨L,hL,hLb⟩ := ProjectionWeak.isH01Poisson_uniform_w12Size_le hΩ hb
  refine ⟨R/16,by positivity,by linarith,η,η.contDiff,η.hasCompactSupport,hηR,hη1,
    K*(B+A*L),by positivity,?_⟩
  intro f P hf hP
  let w := hP.1.memW1p.someWitness
  let v0 : E → ℝ := fun x => β x*(euclideanGraphLift χ ⁻¹' Ω).indicator
    (P ∘ euclideanGraphLift χ) x
  obtain ⟨wv0,hwv0⟩ := hAb Ω HalfPlane hΩ hT P hP.1 w
  have he : EqOn v0 (P ∘ euclideanGraphLift χ) D := by
    intro x hx
    change β x * _ = _
    rw [hβ1 hx.1,indicator_of_mem (hDS hx),one_mul]
  have hloc := SignedGreen.rough_localized_graph_poisson hΩ hT
    (hχ.of_le (by norm_num)) hχc η.contDiff η.hasCompactSupport
    (fun x hx => hlocal x (hηR hx)) hf hP
  obtain ⟨hfη,hfηb⟩ := hBb Ω HalfPlane hΩ hT.measurableSet
    (fun _ hx => hDS ⟨hηs hx.1,hx.2⟩) f hf
  obtain ⟨wv,hreg,hwv⟩ := hKb Ω D hD hDS inter_subset_right f P v0
    (fun _ hx => ⟨hηs hx.1,hx.2⟩) wv0 hfη he hloc
  refine ⟨hloc,?_,wv,hreg,?_⟩
  · intro x hx
    change η x * _ = _
    rw [hη1 hx.1,indicator_of_mem ((hlocal x (ball_subset_ball (by linarith) hx.1)).mpr hx.2),one_mul]
  · intro wd
    have henergy := hLb f P hf hP w
    have hvb := hwv0.trans (mul_le_mul_of_nonneg_left henergy hA.le)
    apply (hwv wd).trans
    calc
      _ ≤ K*(B*l2Size Ω f+A*(L*l2Size Ω f)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfηb hvb) hK.le
      _ = _ := by ring

end RadialPower.ProjectionBoundaryGeometry
