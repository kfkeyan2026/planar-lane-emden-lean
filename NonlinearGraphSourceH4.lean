import NonlinearSourceCutoffW22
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

/-- Actual non-flat boundary H4 from a genuine W22 source representative agreeing only on the fixed cutoff supports. -/
theorem graph_localized_replacement_w22_H4_uniform
    {τ:ℝ→ℝ} (hτ:ContDiff ℝ 4 τ) (hcτ:HasCompactSupport τ)
    {η : Fin 3 → E → ℝ} (hη : ∀ i, ContDiff ℝ 4 (η i))
    (hc : ∀ i, HasCompactSupport (η i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (D : Fin 3 → Set E)
      (_hD : ∀ i, IsOpen (D i)) (_hDΩ : ∀ i, D i ⊆ euclideanGraphLift τ ⁻¹' Ω)
      (_hDH : ∀ i, D i ⊆ HP) (f P v R : E → ℝ) (A : ℝ)
      (_hs : ∀ i, tsupport (η i) ∩ HP ⊆ D i)
      (_h01 : EqOn (η 0) (fun _ => 1) (D 1))
      (_h12 : EqOn (η 1) (fun _ => 1) (D 2))
      (wb : DeGiorgi.MemW1pWitness 2 v HP),
      HasActualW22Bound R HP A → EqOn v (P∘euclideanGraphLift τ) (D 0) →
      (∀i,∀x∈tsupport (η i)∩HP,f (euclideanGraphLift τ x)=R x) →
      (∀ i, LocalizedGraphPoisson Ω HP τ (η i) f P) →
      ∃ wv : DeGiorgi.MemW1pWitness 2
          (graphCutoffProfile Ω τ (η 2) P) HP,
        (∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) HP) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2
          (fun x => wv.weakGrad x j) HP) (k : Fin 2),
          MemW2 (fun x => wj.weakGrad x k) HP) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2
          (fun x => wv.weakGrad x j) HP) (k : Fin 2)
          (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) HP)
          (wjkd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2
            (fun x => wjk.weakGrad x i) HP),
          w22Size wjk wjkd  ≤  C*(A+w12Size wb)) := by
  have hm(i:Fin 3):=actual_w22_cutoff_replacement_uniform ((hη i).of_le (by norm_num)) (hc i)
  choose M hM hMb using hm
  obtain ⟨K,hK,hKb⟩:=triple_localized_graph_H4_uniform_norm hτ hcτ hη hc
  let B:=M 0+M 1+M 2+1
  have hB:0<B:=by dsimp [B]; linarith [hM 0,hM 1,hM 2]
  refine ⟨K*B,mul_pos hK hB,?_⟩
  intro Ω D hD hDΩ hDH f P v R A hs h01 h12 wb hf he hRep hP
  have hHP:IsOpen HP:=isOpen_lt continuous_const (by fun_prop)
  have hA:0 ≤ A:=by obtain ⟨w,wd,hw⟩:=hf; exact (w22Size_nonneg w wd).trans hw
  have hzall(i:Fin 3):HasActualW22Bound (fun x=>η i x*f (euclideanGraphLift τ x)) HP (M i*A):=
    hMb i hHP hf (hRep i)
  unfold HasActualW22Bound at hzall
  choose z zd hz using hzall
  have hz0:l2Size HP (fun x=>η 0 x*f (euclideanGraphLift τ x)) ≤ M 0*A:=
    (w12Size_value_le (z 0)).trans ((w22Size_first_le (z 0) (zd 0)).trans (hz 0))
  have hz1:w12Size (z 1) ≤ M 1*A:=(w22Size_first_le (z 1) (zd 1)).trans (hz 1)
  obtain ⟨wv,hr1,hr2,hbound⟩:=hKb Ω D hD hDΩ hDH f P v hs h01 h12 wb
    (z 0).memLp (z 1) (z 2) (zd 2) he hP
  refine ⟨wv,hr1,hr2,?_⟩
  intro j wj k wjk wjkd
  apply (hbound j wj k wjk wjkd).trans
  have hw:=w12Size_nonneg wb
  have hz2:=hz 2
  have hsum:l2Size HP (fun x=>η 0 x*f (euclideanGraphLift τ x))+w12Size (z 1)+
      w22Size (z 2) (zd 2)+w12Size wb ≤ B*(A+w12Size wb):=by
    dsimp [B]
    nlinarith [hM 0,hM 1,hM 2]
  exact (mul_le_mul_of_nonneg_left hsum hK.le).trans_eq (by ring)

end RadialPower.Residual.Spatial
