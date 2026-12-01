import ProjectionTripleCutoffNorm
import ProjectionPullbackSourceNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Actual original forcing jets replace all three localized source norms.
Every source witness and its second derivatives are constructed internally. -/
theorem triple_localized_graph_H4_original_source_bound {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ)
    {η : Fin 3 → EuclideanPlane → ℝ}
    (hη : ∀ i,ContDiff ℝ 4 (η i)) (hηc : ∀ i,HasCompactSupport (η i)) :
    ∃ C : ℝ,0 < C ∧ ∀ (Ω : Set EuclideanPlane) (D : Fin 3 → Set EuclideanPlane)
      (_hD : ∀ i,IsOpen (D i))
      (_hDS : ∀ i,D i ⊆ euclideanGraphLift χ ⁻¹' Ω) (_hDT : ∀ i,D i ⊆ HalfPlane)
      (f P v : EuclideanPlane → ℝ) (_hf : ContDiff ℝ 2 f)
      (M : ℝ) (_hM : 0 ≤ M)
      (_hb : ∀ i : Fin 3,∀ y ∈ euclideanGraphLift χ '' tsupport (η i),
        ∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M)
      (_hs : ∀ i,tsupport (η i) ∩ HalfPlane ⊆ D i)
      (_h01 : EqOn (η 0) (fun _ => 1) (D 1))
      (_h12 : EqOn (η 1) (fun _ => 1) (D 2))
      (wb : DeGiorgi.MemW1pWitness 2 v HalfPlane),
      EqOn v (P ∘ euclideanGraphLift χ) (D 0) →
      (∀ i,LocalizedGraphPoisson Ω HalfPlane χ (η i) f P) →
      ∃ wv : DeGiorgi.MemW1pWitness 2 (graphCutoffProfile Ω χ (η 2) P) HalfPlane,
        (∀ j : Fin 2,MemW2 (fun x => wv.weakGrad x j) HalfPlane) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane)
          (k : Fin 2),MemW2 (fun x => wj.weakGrad x k) HalfPlane) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane)
          (k : Fin 2) (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) HalfPlane)
          (wjkd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => wjk.weakGrad x i) HalfPlane),
          w22Size wjk wjkd ≤ C*(M+w12Size wb)) := by
  obtain ⟨K,hK,hKb⟩ := triple_localized_graph_H4_uniform_norm hχ hχc hη hηc
  have hsrc (i : Fin 3) := compact_cutoff_pullback_uniform_w22Size_le
    ((hη i).of_le (by norm_num)) (hηc i)
    (euclideanGraphLift_contDiff (hχ.of_le (by norm_num)))
  choose B hB hBb using hsrc
  let A := B 0+B 1+B 2
  have hA : 0 < A := by dsimp [A]; exact add_pos (add_pos (hB 0) (hB 1)) (hB 2)
  refine ⟨K*(1+A),by positivity,?_⟩
  intro Ω D hD hDS hDT f P v hf M hM hb hs h01 h12 wb he hP
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hfreg (i : Fin 3) : MemW2 (fun x => η i x*f (euclideanGraphLift χ x)) HalfPlane :=
    graph_cutoff_classical_source_memW2 hT (hχ.of_le (by norm_num))
      ((hη i).of_le (by norm_num)) (hηc i) hf
  choose wf hwf using hfreg
  let wfd (i : Fin 3) (j : Fin 2) := (hwf i j).someWitness
  have hbound (i : Fin 3) : w22Size (wf i) (wfd i) ≤ B i*M :=
    hBb i f hf M hM (hb i) HalfPlane hT (wf i) (wfd i)
  have h0 := ((w12Size_value_le (wf 0)).trans (w22Size_first_le (wf 0) (wfd 0))).trans (hbound 0)
  have h1 := (w22Size_first_le (wf 1) (wfd 1)).trans (hbound 1)
  have h2 := hbound 2
  obtain ⟨wv,hreg,hreg2,hboundv⟩ := hKb Ω D hD hDS hDT f P v hs h01 h12 wb
    (wf 0).memLp (wf 1) (wf 2) (wfd 2) he hP
  refine ⟨wv,hreg,hreg2,?_⟩
  intro j wj k wjk wjkd
  apply (hboundv j wj k wjk wjkd).trans
  have hsum : l2Size HalfPlane (fun x => η 0 x*f (euclideanGraphLift χ x))+
      w12Size (wf 1)+w22Size (wf 2) (wfd 2)+w12Size wb ≤ A*M+w12Size wb := by
    dsimp [A]; nlinarith
  calc
    _ ≤ K*(A*M+w12Size wb) := mul_le_mul_of_nonneg_left hsum hK.le
    _ ≤ K*((1+A)*(M+w12Size wb)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      have hw := w12Size_nonneg wb
      nlinarith
    _ = _ := by ring

end RadialPower.ProjectionBoundaryGeometry
