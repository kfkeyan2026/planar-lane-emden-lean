import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter Topology Metric
open scoped Topology BoundedContinuousFunction

namespace PlanarArxiv.LogInverse

theorem PaperLogInfinityCompactness {ι : Type*}
    (F : ι → (EuclideanSpace ℝ (Fin 2) →ᵇ ℝ))
    (L : ι → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hF : ∀ i x, |F i x| ≤ M)
    (hL : ∀ i, |L i| ≤ M)
    (hEqui : Equicontinuous (fun i x => F i x))
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ i x, R ≤ ‖x‖ → |F i x - L i| ≤ ε) :
    IsCompact (closure (Set.range F)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let G : ι → OnePoint E → ℝ :=
    fun i z => (show Option E from z).elim (L i) (F i)
  have hG_infty (i : ι) : G i OnePoint.infty = L i := rfl
  have hG_coe (i : ι) (x : E) : G i (x : OnePoint E) = F i x := rfl
  have hG_bound : ∀ z : OnePoint E, ∀ i, |G i z| ≤ M := by
    rw [OnePoint.forall]
    constructor
    · intro i
      simpa only [hG_infty] using hL i
    · intro x i
      simpa only [hG_coe] using hF i x
  have hG_equi : Equicontinuous G := by
    change ∀ z : OnePoint E, EquicontinuousAt G z
    rw [OnePoint.forall]
    constructor
    · apply Metric.equicontinuousAt_iff_right.mpr
      intro ε hε
      obtain ⟨R, _, hR⟩ := hTail (ε / 2) (half_pos hε)
      let K : Set E := Metric.closedBall 0 R
      have hK : IsClosed K ∧ IsCompact K :=
        ⟨isClosed_closedBall, isCompact_closedBall (0 : E) R⟩
      have hU : (((↑) : E → OnePoint E) '' Kᶜ ∪
          {OnePoint.infty}) ∈ 𝓝 (OnePoint.infty : OnePoint E) :=
        OnePoint.hasBasis_nhds_infty.mem_iff.mpr ⟨K, hK, subset_rfl⟩
      filter_upwards [hU] with z hz
      intro i
      rcases hz with hz | hz
      · rcases hz with ⟨x, hx, rfl⟩
        have hxR : R ≤ ‖x‖ := by
          apply le_of_not_ge
          intro h
          apply hx
          exact Metric.mem_closedBall.mpr (by
            simpa only [dist_zero_right] using h)
        rw [hG_infty, hG_coe, dist_comm, Real.dist_eq]
        exact lt_of_le_of_lt (hR i x hxR) (half_lt_self hε)
      · have hz' : z = OnePoint.infty := Set.mem_singleton_iff.mp hz
        simpa only [hz', dist_self] using hε
    · intro x
      apply Metric.equicontinuousAt_iff_right.mpr
      intro ε hε
      have hx := Metric.equicontinuousAt_iff_right.mp (hEqui x) ε hε
      rw [OnePoint.nhds_coe_eq]
      change ∀ᶠ (y : E) in 𝓝 x, ∀ i,
        dist (G i (x : OnePoint E)) (G i (y : OnePoint E)) < ε
      simpa only [hG_coe] using hx
  have hG_cont (i : ι) : Continuous (G i) := by
    rw [continuous_iff_continuousAt]
    intro z
    change Tendsto (G i) (𝓝 z) (𝓝 (G i z))
    apply Metric.nhds_basis_ball.tendsto_right_iff.mpr
    intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (hG_equi z) ε hε]
      with w hw
    exact Metric.mem_ball.mpr (by simpa only [dist_comm] using hw i)
  let H : ι → (OnePoint E →ᵇ ℝ) := fun i =>
    { toContinuousMap := ⟨G i, hG_cont i⟩
      map_bounded' := by
        refine ⟨M + M, fun z w => ?_⟩
        have hz := abs_le.mp (hG_bound z i)
        have hw := abs_le.mp (hG_bound w i)
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [hz.1, hw.2], by linarith [hz.2, hw.1]⟩ }
  have hH_apply (i : ι) (z : OnePoint E) : H i z = G i z := rfl
  have hH_range (f : OnePoint E →ᵇ ℝ) (z : OnePoint E)
      (hf : f ∈ Set.range H) : f z ∈ Set.Icc (-M) M := by
    obtain ⟨i, rfl⟩ := hf
    exact abs_le.mp (by simpa only [hH_apply] using hG_bound z i)
  have hH_equi :
      Equicontinuous ((↑) : Set.range H → OnePoint E → ℝ) := by
    intro z
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (hG_equi z) ε hε]
      with w hw
    rintro ⟨f, hf⟩
    obtain ⟨i, rfl⟩ := hf
    change dist (H i z) (H i w) < ε
    simpa only [hH_apply] using hw i
  have hH_compact : IsCompact (closure (Set.range H)) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc
      (Set.range H) hH_range hH_equi
  let coeMap : C(E, OnePoint E) := ⟨(↑), OnePoint.continuous_coe⟩
  let restrict : (OnePoint E →ᵇ ℝ) → (E →ᵇ ℝ) :=
    fun f => f.compContinuous coeMap
  have hImage : IsCompact (restrict '' closure (Set.range H)) :=
    hH_compact.image (BoundedContinuousFunction.continuous_compContinuous coeMap)
  refine hImage.of_isClosed_subset isClosed_closure ?_
  apply closure_minimal _ hImage.isClosed
  rintro _ ⟨i, rfl⟩
  refine ⟨H i, subset_closure ⟨i, rfl⟩, ?_⟩
  apply BoundedContinuousFunction.ext
  intro x
  rfl

end PlanarArxiv.LogInverse
