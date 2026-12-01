import NonlinearCutoffW22Extension
import NonlinearLocalizedSourceH4
import NonlinearLocalizedSourceReplacement
import LinearWeakGreenTesting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Actual local classical Poisson equations, with only a local genuine W22
forcing bound, produce the nested cutoff's true fourth weak derivatives.
The original solution has no H3/H4 hypothesis. -/
theorem compact_classical_flat_H4_local_source_uniform
    {η : Fin 3 → E → ℝ} (hη : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (η i))
    (hc : ∀ i, HasCompactSupport (η i))
    {ζ : E → ℝ} (hζ : ContDiff ℝ 2 ζ) (hζc : HasCompactSupport ζ)
    (hζ1 : ∀ i, EqOn ζ (fun _ => 1) (tsupport (η i))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω U : Set E) (_hΩ : IsOpen Ω)
      (_hb : Bornology.IsBounded Ω) (_hU : IsOpen U) (_hζU : tsupport ζ ⊆ U)
      (D : Fin 3 → Set E) (_hD : ∀ i, IsOpen (D i))
      (_hDΩ : ∀ i, D i ⊆ Ω) (_hDH : ∀ i, D i ⊆ HP)
      (_hs : ∀ i, tsupport (η i) ∩ HP ⊆ D i)
      (_hdom : ∀ i,∀ x∈tsupport (η i),x∈Ω ↔ x∈HP)
      (_h01 : EqOn (η 0) (fun _ => 1) (D 1))
      (_h12 : EqOn (η 1) (fun _ => 1) (D 2))
      (P F : E → ℝ) (A : ℝ)
      (_hP : ContDiff ℝ 2 P) (_hPc : HasCompactSupport P)
      (_hPs : tsupport P ⊆ Ω)
      (wb : DeGiorgi.MemW1pWitness 2 P HP),
      ContDiffOn ℝ 2 F U → HasActualW22Bound F U A →
      (∀ i,∀ x∈tsupport (η i),-Laplacian.laplacian P x=F x) →
      ∃ wv : DeGiorgi.MemW1pWitness 2
          (graphCutoffProfile Ω (fun _ => 0) (η 2) P) HP,
        (∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) HP) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2
          (fun x => wv.weakGrad x j) HP) (k : Fin 2),
          MemW2 (fun x => wj.weakGrad x k) HP) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2
          (fun x => wv.weakGrad x j) HP) (k : Fin 2)
          (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) HP)
          (wjkd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2
            (fun x => wjk.weakGrad x i) HP),
          w22Size wjk wjkd ≤ C*(A+w12Size wb)) := by
  have hη4 (i : Fin 3) : ContDiff ℝ 4 (η i) := (hη i).of_le (by norm_cast)
  obtain ⟨K,hK,hKb⟩ := flat_localized_source_w22_H4_uniform hη4 hc
  obtain ⟨B,hB,hBb⟩ := compact_cutoff_w22_extension_uniform hζ hζc
  refine ⟨K*(B+1),by positivity,?_⟩
  intro Ω U hΩ hb hU hζU D hD hDΩ hDH hs hdom h01 h12 P F A hP hPc hPs wb hF hf heq
  have hA : 0 ≤ A := by obtain ⟨w,wd,hw⟩ := hf; exact (w22Size_nonneg w wd).trans hw
  obtain ⟨hg,hgc,hgW⟩ := hBb U F A hU hζU hF hf
  have hHP : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  have hactual := ProjectedLinear.compact_C2_test_isH01Poisson hΩ hb hP hPc hPs
  have hsource : Continuous (fun x => -Laplacian.laplacian P x) :=
    (continuous_iff_continuousAt.mpr (fun _ => hP.contDiffAt.continuousAt_laplacian)).neg
  have hLP (i : Fin 3) : LocalizedGraphPoisson Ω HP (fun _ => 0) (η i)
      (fun x => ζ x*F x) P := by
    have hdom' : ∀ x∈tsupport (η i),
        x∈euclideanGraphLift (fun _ => 0) ⁻¹' Ω ↔ x∈HP := by
      simpa only [ClassicalBridge.euclideanGraphLift_zero,preimage_id] using hdom i
    have ht := compact_C2_localized_graph_poisson hΩ hb hHP
      (χ := fun _ => 0) contDiff_const (HasCompactSupport.zero : HasCompactSupport (0 : ℝ → ℝ))
      (hη i) (hc i) hdom' hsource hactual
    apply ht.replace_source
    rintro x ⟨y,hy,rfl⟩
    simp only [ClassicalBridge.euclideanGraphLift_zero,id_eq]
    rw [hζ1 i hy,one_mul]
    exact heq i y hy
  obtain ⟨wv,hreg,hreg2,hbound⟩ := hKb Ω D hD hDΩ hDH (fun x => ζ x*F x) P P
    (B*A) hs h01 h12 wb (hgW.restrict hHP (subset_univ HP)) (fun _ _ => rfl) hLP
  refine ⟨wv,hreg,hreg2,?_⟩
  intro j wj k wjk wjkd
  apply (hbound j wj k wjk wjkd).trans
  have hw := w12Size_nonneg wb
  have hm : B*A+w12Size wb ≤ (B+1)*(A+w12Size wb) := by nlinarith
  exact (mul_le_mul_of_nonneg_left hm hK.le).trans_eq (by ring)

end RadialPower.Residual.Spatial
