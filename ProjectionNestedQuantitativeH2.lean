import ProjectionCutoffScalarL2Norm
import ProjectionNestedScalarIdentity
import ProjectionGraphLocalizedEquation
import ProjectionGraphH2
import ProjectionSobolevH2Norm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace BigOperators
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem localized_graph_poisson_H2_uniform_norm {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω D : Set EuclideanPlane) (_hD : IsOpen D)
      (_hDS : D ⊆ euclideanGraphLift χ ⁻¹' Ω) (_hDT : D ⊆ HalfPlane)
      (f P v : EuclideanPlane → ℝ) (_hs : tsupport η ∩ HalfPlane ⊆ D)
      (wv0 : DeGiorgi.MemW1pWitness 2 v HalfPlane),
      MemLp (fun x => η x*f (euclideanGraphLift χ x)) 2 (volume.restrict HalfPlane) →
      EqOn v (P ∘ euclideanGraphLift χ) D →
      LocalizedGraphPoisson Ω HalfPlane χ η f P →
      ∃ wv : DeGiorgi.MemW1pWitness 2
        (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
        (∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv.weakGrad x j) HalfPlane) ∧
        (∀ wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane,
          w22Size wv wd ≤ C*(l2Size HalfPlane (fun x => η x*f (euclideanGraphLift χ x))+w12Size wv0)) := by
  let a (j : Fin 2) (x : EuclideanPlane) :=
    (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j
  have ha (j : Fin 2) := graph_cutoff_coefficient_C1_compact hχ hη hηc j
  obtain ⟨B,hB,hBb⟩ := cutoffScalarSource_uniform_l2Size_le
    (a := a) (fun j => (ha j).1) (fun j => (ha j).2)
  obtain ⟨M,hM,hMb⟩ := compactC1MultiplyWitness_uniform_w12Size_le
    (hη.of_le (by norm_num)) hηc
  obtain ⟨K,hK,hKb⟩ := compact_graph_poisson_H2_w12_estimate hχ hχc
  refine ⟨M+2*K*(M+B),by positivity,?_⟩
  intro Ω D hD hDS hDT f P v hs wv0 hf he hP
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨_,hv,wu,wv,_,_,hg,heq⟩ := hP
  obtain ⟨wF,hid⟩ := nested_cutoff_scalar_identity hT hD hDS hDT wu wv0 he hs hχ hη hηc
  obtain ⟨hzmem,hz⟩ := hBb HalfPlane v (fun x => η x*f (euclideanGraphLift χ x)) wv0 hf
  have hgnew := hzmem.ae_eq hid.symm
  have heqnew := (sobolev_forcing_scalar_reduction hT wv wF
    (hg.mono_measure Measure.restrict_le_self)
    (fun φ hφ wφ => (heq φ hφ wφ).2.2.2)).2
  have hreg := compact_graph_poisson_H2 hχ hχc hv wv hgnew heqnew
  refine ⟨wv,hreg,?_⟩
  have hvm : w12Size wv ≤ M*w12Size wv0 := by
    rw [w12Size_congr_ae hT wv
      (compactC1MultiplyWitness hT wv0 (hη.of_le (by norm_num)) hηc)
      (nested_cutoff_value_eq_ae hT hDS he hs)]
    exact hMb HalfPlane hT v wv0
  have hzg : l2Size HalfPlane
      (fun x => cutoffForcing (euclideanGraphLift χ ⁻¹' Ω) (graphCoefficientField χ)
        wu.weakGrad (f ∘ euclideanGraphLift χ) η x-∑ j, (wF j).weakGrad x j) ≤
      B*(l2Size HalfPlane (fun x => η x*f (euclideanGraphLift χ x))+w12Size wv0) := by
    exact (l2Size_congr_ae hid).trans_le hz
  intro wd
  have hf0 := l2Size_nonneg HalfPlane (fun x => η x*f (euclideanGraphLift χ x))
  have hw0 := w12Size_nonneg wv0
  have hh (j : Fin 2) : w12Size (wd j) ≤ K*(M+B)*
      (l2Size HalfPlane (fun x => η x*f (euclideanGraphLift χ x))+w12Size wv0) := by
    apply (hKb hv wv hgnew heqnew j (wd j)).trans
    calc
      _ ≤ K*(M*w12Size wv0+B*(l2Size HalfPlane (fun x => η x*f (euclideanGraphLift χ x))+w12Size wv0)) :=
        mul_le_mul_of_nonneg_left (add_le_add hvm hzg) hK.le
      _ ≤ K*((M+B)*(l2Size HalfPlane (fun x => η x*f (euclideanGraphLift χ x))+w12Size wv0)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hK.le
      _ = _ := by ring
  have h0 := hh 0
  have h1 := hh 1
  unfold w22Size
  simp only [Fin.sum_univ_two]
  nlinarith

end RadialPower.ProjectionBoundaryGeometry
