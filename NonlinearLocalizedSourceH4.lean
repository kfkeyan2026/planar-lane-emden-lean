import NonlinearSpatialW22Algebra
import ProjectionTripleCutoffNorm
import ProjectionClassicalInteriorPatch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The actual flat three-cutoff elliptic bootstrap needs only a genuine
W22 source size. It does not require a pointwise bound on source Hessians. -/
theorem flat_localized_source_w22_H4_uniform
    {η : Fin 3 → E → ℝ} (hη : ∀ i, ContDiff ℝ 4 (η i))
    (hc : ∀ i, HasCompactSupport (η i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (D : Fin 3 → Set E)
      (_hD : ∀ i, IsOpen (D i)) (_hDΩ : ∀ i, D i ⊆ Ω)
      (_hDH : ∀ i, D i ⊆ HP) (f P v : E → ℝ) (A : ℝ)
      (_hs : ∀ i, tsupport (η i) ∩ HP ⊆ D i)
      (_h01 : EqOn (η 0) (fun _ => 1) (D 1))
      (_h12 : EqOn (η 1) (fun _ => 1) (D 2))
      (wb : DeGiorgi.MemW1pWitness 2 v HP),
      HasActualW22Bound f HP A → EqOn v P (D 0) →
      (∀ i, LocalizedGraphPoisson Ω HP (fun _ => 0) (η i) f P) →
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
  have hη2 (i : Fin 3) : ContDiff ℝ 2 (η i) := (hη i).of_le (by norm_num)
  have hm (i : Fin 3) := compactC2_mul_uniform_w22Size_le (hη2 i) (hc i)
  choose M hM hMb using hm
  obtain ⟨K,hK,hKb⟩ := triple_localized_graph_H4_uniform_norm
    (χ := fun _ => 0) contDiff_const (HasCompactSupport.zero : HasCompactSupport (0 : ℝ → ℝ)) hη hc
  let B := M 0+M 1+M 2+1
  have hB : 0 < B := by dsimp [B]; linarith [hM 0,hM 1,hM 2]
  refine ⟨K*B,mul_pos hK hB,?_⟩
  intro Ω D hD hDΩ hDH f P v A hs h01 h12 wb hf he hP
  obtain ⟨wf,wfd,hf⟩ := hf
  have hA : 0 ≤ A := (w22Size_nonneg wf wfd).trans hf
  have hHP : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  let z (i : Fin 3) := compactC1MultiplyWitness hHP wf
    ((hη2 i).of_le (by norm_num)) (hc i)
  let zd (i : Fin 3) (j : Fin 2) :=
    (compactC2MultiplyWitness_gradient_memW12 hHP wf
      (fun k => (wfd k).memW1p) (hη2 i) (hc i) j).someWitness
  have hzb (i : Fin 3) : w22Size (z i) (zd i) ≤ M i*A :=
    (hMb i HP hHP f wf wfd (z i) (zd i)).trans
      (mul_le_mul_of_nonneg_left hf (hM i).le)
  have hz0 : l2Size HP (fun x => η 0 x*f x) ≤ M 0*A :=
    (w12Size_value_le (z 0)).trans ((w22Size_first_le (z 0) (zd 0)).trans (hzb 0))
  have hz1 : w12Size (z 1) ≤ M 1*A :=
    (w22Size_first_le (z 1) (zd 1)).trans (hzb 1)
  -- Keep the actual witnesses definitionally unchanged under the flat chart.
  have hflat : euclideanGraphLift (fun _ => 0) = id := ClassicalBridge.euclideanGraphLift_zero
  have heq (i : Fin 3) : (fun x => η i x*f x) =ᵐ[volume.restrict HP]
      (fun x => η i x*f (euclideanGraphLift (fun _ => 0) x)) :=
    Eventually.of_forall (fun x => by rw [hflat]; rfl)
  let zz (i : Fin 3) := sobolevRepresentativeWitness (z i) (heq i)
  have hz1' : w12Size (zz 1) ≤ M 1*A := by
    rw [w12Size_congr_ae hHP (zz 1) (z 1) (heq 1).symm]
    exact hz1
  have hz2' : w22Size (zz 2) (zd 2) ≤ M 2*A := by
    rw [w22Size_congr_ae hHP (zz 2) (zd 2) (z 2) (zd 2) (heq 2).symm]
    exact hzb 2
  simp_rw [hflat, id_eq, Function.comp_id, preimage_id] at hKb
  obtain ⟨wv,hreg,hreg2,hb⟩ := hKb Ω D hD hDΩ hDH f P v hs h01 h12 wb
    (z 0).memLp (zz 1) (zz 2) (zd 2) he hP
  refine ⟨wv,hreg,hreg2,?_⟩
  intro j wj k wjk wjkd
  apply (hb j wj k wjk wjkd).trans
  have hw := w12Size_nonneg wb
  have hsum : l2Size HP (fun x => η 0 x*f x)+w12Size (zz 1)+
      w22Size (zz 2) (zd 2)+w12Size wb ≤ B*(A+w12Size wb) := by
    dsimp [B]
    nlinarith [hM 0,hM 1,hM 2]
  exact (mul_le_mul_of_nonneg_left hsum hK.le).trans_eq (by ring)

end RadialPower.Residual.Spatial
