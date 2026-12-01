import ProjectionClassicalFiniteBoundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Actual local graph H2 at any center, including interior centers. -/
theorem local_graph_uniform_H2 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ)
    {c0 : EuclideanPlane} {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ x ∈ ball c0 R, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) :
    ∃ r > 0, r < R ∧ ∃ η : EuclideanPlane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ ball c0 R ∧
      EqOn η (fun _ => 1) (ball c0 r) ∧
      ∀ f P : EuclideanPlane → ℝ, ContDiff ℝ 2 f → ProjectionWeak.IsH01Poisson Ω f P →
        LocalizedGraphPoisson Ω HalfPlane χ η f P ∧
        EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x)
          (P ∘ euclideanGraphLift χ) (ball c0 r ∩ HalfPlane) ∧
        ∃ wv : DeGiorgi.MemW1pWitness 2
          (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
          ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv.weakGrad x j) HalfPlane := by
  let β : ContDiffBump c0 := ⟨R/4,R/2,by positivity,by linarith⟩
  have hβs : tsupport β ⊆ ball c0 R := by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (show β.rOut < R by change R/2 < R; linarith)
  have hβ1 : EqOn (β : EuclideanPlane → ℝ) (fun _ => 1) (ball c0 (R/4)) := by
    intro x hx
    exact β.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  refine ⟨R/4,by positivity,by linarith,β,β.contDiff,β.hasCompactSupport,hβs,hβ1,?_⟩
  intro f P hf hP
  have hinner : LocalizedGraphPoisson Ω HalfPlane χ β f P :=
    compact_C2_localized_graph_poisson hΩ hΩb hT (hχ.of_le (by norm_num)) hχc
      β.contDiff β.hasCompactSupport (fun x hx => hlocal x (hβs hx)) hf.continuous hP
  refine ⟨hinner,?_,localized_graph_poisson_H2 hΩ (hχ.of_le (by norm_num)) hχc
    (β.contDiff.of_le (by norm_cast)) β.hasCompactSupport hinner⟩
  intro x hx
  have hxR : x ∈ ball c0 R := ball_subset_ball (by linarith : R/4 ≤ R) hx.1
  change β x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x = _
  rw [hβ1 hx.1,indicator_of_mem ((hlocal x hxR).mpr hx.2),one_mul]

/-- Actual nested-cutoff H3 at any local half-plane agreement center. -/
theorem local_graph_uniform_H3 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ)
    {c0 : EuclideanPlane} {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ x ∈ ball c0 R, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) :
    ∃ r > 0, r < R ∧ ∃ η : EuclideanPlane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ ball c0 R ∧
      EqOn η (fun _ => 1) (ball c0 r) ∧
      ∀ f P : EuclideanPlane → ℝ, ContDiff ℝ 2 f → ProjectionWeak.IsH01Poisson Ω f P →
        LocalizedGraphPoisson Ω HalfPlane χ η f P ∧
        EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x)
          (P ∘ euclideanGraphLift χ) (ball c0 r ∩ HalfPlane) ∧
        ∃ wv : DeGiorgi.MemW1pWitness 2
          (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
          ∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) HalfPlane := by
  obtain ⟨r0,hr0,hr0R,η0,hη0,hη0c,hη0s,hη01,hall⟩ :=
    local_graph_uniform_H2 hΩ hΩb hχ hχc hR hlocal
  let β : ContDiffBump c0 := ⟨r0/4,r0/2,by positivity,by linarith⟩
  have hβs : tsupport β ⊆ Metric.ball c0 r0 := by
    rw [β.tsupport_eq]
    exact Metric.closedBall_subset_ball (show β.rOut < r0 by change r0/2 < r0; linarith)
  have hβ1 : EqOn (β : EuclideanPlane → ℝ) (fun _ => 1)
      (Metric.ball c0 (r0/4)) := by
    intro x hx
    exact β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hbR : Metric.ball c0 r0 ⊆
      Metric.ball c0 R := Metric.ball_subset_ball hr0R.le
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  refine ⟨r0/4,by positivity,by linarith,
    β,β.contDiff,β.hasCompactSupport,hβs.trans hbR,hβ1,?_⟩
  intro f P hf hP
  obtain ⟨_,hagree,w0,hw0⟩ := hall f P hf hP
  have hinner : LocalizedGraphPoisson Ω HalfPlane χ β f P :=
    compact_C2_localized_graph_poisson hΩ hΩb hT (hχ.of_le (by norm_num)) hχc
      β.contDiff β.hasCompactSupport (fun x hx => hlocal x (hbR (hβs hx))) hf.continuous hP
  refine ⟨hinner,?_,?_⟩
  · intro x hx
    have hxR : x ∈ Metric.ball c0 R := by
      apply hbR
      exact Metric.ball_subset_ball (show r0/4 ≤ r0 by linarith) hx.1
    change β x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x = _
    rw [hβ1 hx.1,indicator_of_mem ((hlocal x hxR).mpr hx.2),one_mul]
  · apply localized_graph_poisson_H3_of_outer_H2 (Metric.isOpen_ball.inter hT)
      (hχ.of_le (by norm_num)) hχc (D := Metric.ball c0 r0 ∩ HalfPlane)
      (wv0 := w0) (η := β) (f := f) (P := P)
    · intro x hx
      exact (hlocal x (hbR hx.1)).mpr hx.2
    · exact inter_subset_right
    · exact β.contDiff.of_le (by norm_cast)
    · exact β.hasCompactSupport
    · intro x hx
      exact ⟨hβs hx.1,hx.2⟩
    · exact hf.of_le (by norm_num)
    · exact hw0
    · exact hagree
    · exact hinner

/-- Actual nested-cutoff H4 at any local half-plane agreement center. -/
theorem local_graph_uniform_H4 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ)
    {c0 : EuclideanPlane} {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ x ∈ ball c0 R, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) :
    ∃ r > 0, r < R ∧ ∃ η : EuclideanPlane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ ball c0 R ∧
      EqOn η (fun _ => 1) (ball c0 r) ∧
      ∀ f P : EuclideanPlane → ℝ, ContDiff ℝ 2 f → ProjectionWeak.IsH01Poisson Ω f P →
        LocalizedGraphPoisson Ω HalfPlane χ η f P ∧
        EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x)
          (P ∘ euclideanGraphLift χ) (ball c0 r ∩ HalfPlane) ∧
        ∃ wv : DeGiorgi.MemW1pWitness 2
          (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
          (∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) HalfPlane) ∧
          ∀ j : Fin 2, ∀ wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane,
            ∀ k : Fin 2, MemW2 (fun x => wj.weakGrad x k) HalfPlane := by
  obtain ⟨r0,hr0,hr0R,η0,hη0,hη0c,hη0s,hη01,hall⟩ :=
    local_graph_uniform_H3 hΩ hΩb hχ hχc hR hlocal
  let β : ContDiffBump c0 := ⟨r0/4,r0/2,by positivity,by linarith⟩
  have hβs : tsupport β ⊆ Metric.ball c0 r0 := by
    rw [β.tsupport_eq]
    exact Metric.closedBall_subset_ball (show β.rOut < r0 by change r0/2 < r0; linarith)
  have hβ1 : EqOn (β : EuclideanPlane → ℝ) (fun _ => 1)
      (Metric.ball c0 (r0/4)) := by
    intro x hx
    exact β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hbR : Metric.ball c0 r0 ⊆
      Metric.ball c0 R := Metric.ball_subset_ball hr0R.le
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  refine ⟨r0/4,by positivity,by linarith,
    β,β.contDiff,β.hasCompactSupport,hβs.trans hbR,hβ1,?_⟩
  intro f P hf hP
  obtain ⟨_,hagree,w0,hw0⟩ := hall f P hf hP
  have hinner : LocalizedGraphPoisson Ω HalfPlane χ β f P :=
    compact_C2_localized_graph_poisson hΩ hΩb hT (hχ.of_le (by norm_num)) hχc
      β.contDiff β.hasCompactSupport (fun x hx => hlocal x (hbR (hβs hx))) hf.continuous hP
  refine ⟨hinner,?_,?_⟩
  · intro x hx
    have hxR : x ∈ Metric.ball c0 R := by
      apply hbR
      exact Metric.ball_subset_ball (show r0/4 ≤ r0 by linarith) hx.1
    change β x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x = _
    rw [hβ1 hx.1,indicator_of_mem ((hlocal x hxR).mpr hx.2),one_mul]
  · apply localized_graph_poisson_H4_of_outer_H3 (Metric.isOpen_ball.inter hT)
      (hχ.of_le (by norm_num)) hχc (D := Metric.ball c0 r0 ∩ HalfPlane)
      (wv0 := w0) (η := β) (f := f) (P := P)
    · intro x hx
      exact (hlocal x (hbR hx.1)).mpr hx.2
    · exact inter_subset_right
    · exact β.contDiff.of_le (by norm_cast)
    · exact β.hasCompactSupport
    · intro x hx
      exact ⟨hβs hx.1,hx.2⟩
    · exact hf
    · exact hw0
    · exact hagree
    · exact hinner

end RadialPower.ProjectionBoundaryGeometry
