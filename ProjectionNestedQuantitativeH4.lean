import ProjectionNestedQuantitativeH3
import ProjectionGraphCutoffCoefficientThird

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace BigOperators
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Actual inner H4 estimates from outer H3, with the common constant chosen
before every solution and all genuine Sobolev derivative witnesses. -/
theorem localized_graph_poisson_H4_uniform_norm {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ)
    {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ 4 η) (hηc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω D : Set EuclideanPlane) (_hD : IsOpen D)
      (_hDS : D ⊆ euclideanGraphLift χ ⁻¹' Ω) (_hDT : D ⊆ HalfPlane)
      (f P v : EuclideanPlane → ℝ)
      (_hs : tsupport η ∩ HalfPlane ⊆ D)
      (wv0 : DeGiorgi.MemW1pWitness 2 v HalfPlane)
      (wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wv0.weakGrad x j) HalfPlane)
      (wdd : ∀ i j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) HalfPlane)
      (wf : DeGiorgi.MemW1pWitness 2 (fun x => η x*f (euclideanGraphLift χ x)) HalfPlane)
      (wfd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wf.weakGrad x i) HalfPlane),
      EqOn v (P ∘ euclideanGraphLift χ) D →
      LocalizedGraphPoisson Ω HalfPlane χ η f P →
      ∃ wv : DeGiorgi.MemW1pWitness 2
        (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
        (∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) HalfPlane) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane)
          (k : Fin 2), MemW2 (fun x => wj.weakGrad x k) HalfPlane) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane)
          (k : Fin 2) (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) HalfPlane)
          (wjkd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wjk.weakGrad x i) HalfPlane),
          w22Size wjk wjkd ≤ C*(w22Size wf wfd+w22Size wv0 wd+
            ∑ i : Fin 2,w22Size (wd i) (wdd i))) := by
  let a (j : Fin 2) (x : EuclideanPlane) :=
    (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j
  have ha (j : Fin 2) := graph_cutoff_coefficient_C3_compact hχ hη hηc j
  obtain ⟨B,hB,hBb⟩ := cutoffScalarSource_uniform_w22Size_le
    (a := a) (fun j => (ha j).1) (fun j => (ha j).2)
  obtain ⟨M,hM,hMb⟩ := compactC1MultiplyWitness_uniform_w12Size_le
    (hη.of_le (by norm_num)) hηc
  obtain ⟨K,hK,hKb⟩ := compact_graph_poisson_H4_quantitative hχ hχc
  refine ⟨K*(M+B),by positivity,?_⟩
  intro Ω D hD hDS hDT f P v hs wv0 wd wdd wf wfd he hP
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨_,hv,wu,wv,_,_,hg,heq⟩ := hP
  obtain ⟨wF,hid⟩ := nested_cutoff_scalar_identity hT hD hDS hDT wu wv0 he hs
    (hχ.of_le (by norm_num)) (hη.of_le (by norm_num)) hηc
  obtain ⟨wz,wzd,hz⟩ := hBb HalfPlane hT v (fun x => η x*f (euclideanGraphLift χ x))
    wv0 wd wdd wf wfd
  let wg := ProjectionWeak.witnessCongrAE wz hid.symm
  have heqnew := (sobolev_forcing_scalar_reduction hT wv wF
    (hg.mono_measure Measure.restrict_le_self)
    (fun φ hφ wφ => (heq φ hφ wφ).2.2.2)).2
  obtain ⟨h1,h2,h3⟩ := hKb hv wv wg wzd heqnew
  refine ⟨wv,h1,h2,?_⟩
  have hvval := nested_cutoff_value_eq_ae hT hDS he hs
  have hvm : w12Size wv ≤ M*w22Size wv0 wd := by
    rw [w12Size_congr_ae hT wv
      (compactC1MultiplyWitness hT wv0 (hη.of_le (by norm_num)) hηc) hvval]
    exact (hMb HalfPlane hT v wv0).trans
      (mul_le_mul_of_nonneg_left (w22Size_first_le wv0 wd) hM.le)
  have hzg : w22Size wg wzd ≤ B*(w22Size wf wfd+w22Size wv0 wd+
      ∑ i : Fin 2,w22Size (wd i) (wdd i)) := by
    rw [w22Size_congr_ae hT wg wzd wz wzd hid]
    exact hz
  intro j wj k wjk wjkd
  have hh := h3 j wj k wjk wjkd
  have hf := w22Size_nonneg wf wfd
  have hw := w22Size_nonneg wv0 wd
  have hd := Finset.sum_nonneg (s := Finset.univ)
    (fun (i : Fin 2) _ => w22Size_nonneg (wd i) (wdd i))
  apply hh.trans
  calc
    _ ≤ K*(M*w22Size wv0 wd+B*(w22Size wf wfd+w22Size wv0 wd+
        ∑ i : Fin 2,w22Size (wd i) (wdd i))) :=
      mul_le_mul_of_nonneg_left (add_le_add hvm hzg) hK.le
    _ ≤ K*((M+B)*(w22Size wf wfd+w22Size wv0 wd+
        ∑ i : Fin 2,w22Size (wd i) (wdd i))) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hK.le
    _ = _ := by ring

end RadialPower.ProjectionBoundaryGeometry
