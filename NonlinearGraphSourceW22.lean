import NonlinearSpatialW22Algebra
import LinearGraphSobolevNorm
import NonlinearLocalizedSourceH4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace RadialPower.Residual.Spatial

open ProjectionBoundaryRegularity ProjectionBoundaryGeometry

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- A compact C2 graph transports genuine W22 source bounds uniformly. -/
theorem graph_source_w22_uniform
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set E, IsOpen Ω →
      ∀ f : E → ℝ, ∀ A : ℝ,
        HasActualW22Bound f Ω A →
        HasActualW22Bound (f ∘ euclideanGraphLift χ)
          (euclideanGraphLift χ ⁻¹' Ω) (C * A) := by
  obtain ⟨C, hC, hCb⟩ := graph_w22Size_uniform hχ hc
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ f A hf
  obtain ⟨w, wd, hw⟩ := hf
  have hfW2 : MemW2 f Ω :=
    ⟨w, fun j => (wd j).memW1p⟩
  obtain ⟨v, hvd⟩ := memW2_graph_pullback hΩ hχ hc hfW2
  let vd (j : Fin 2) := (hvd j).someWitness
  refine ⟨v, vd, ?_⟩
  exact (hCb Ω hΩ f w wd v vd).trans
    (mul_le_mul_of_nonneg_left hw hC.le)

/-- The actual three-cutoff graph bootstrap requires only a genuine W22
bound on the source pulled back through the fixed compact C4 graph. -/
theorem graph_localized_source_w22_H4_uniform
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ)
    (hc : HasCompactSupport χ)
    {η : Fin 3 → E → ℝ} (hη : ∀ i, ContDiff ℝ 4 (η i))
    (hcη : ∀ i, HasCompactSupport (η i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (D : Fin 3 → Set E)
      (_hD : ∀ i, IsOpen (D i))
      (_hDΩ : ∀ i, D i ⊆ euclideanGraphLift χ ⁻¹' Ω)
      (_hDH : ∀ i, D i ⊆ HP) (f P v : E → ℝ) (A : ℝ)
      (_hs : ∀ i, tsupport (η i) ∩ HP ⊆ D i)
      (_h01 : EqOn (η 0) (fun _ => 1) (D 1))
      (_h12 : EqOn (η 1) (fun _ => 1) (D 2))
      (wb : DeGiorgi.MemW1pWitness 2 v HP),
      HasActualW22Bound (f ∘ euclideanGraphLift χ) HP A →
      EqOn v (P ∘ euclideanGraphLift χ) (D 0) →
      (∀ i, LocalizedGraphPoisson Ω HP χ (η i) f P) →
      ∃ wv : DeGiorgi.MemW1pWitness 2
          (graphCutoffProfile Ω χ (η 2) P) HP,
        (∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) HP) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2
          (fun x => wv.weakGrad x j) HP) (k : Fin 2),
          MemW2 (fun x => wj.weakGrad x k) HP) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2
          (fun x => wv.weakGrad x j) HP) (k : Fin 2)
          (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) HP)
          (wjkd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2
            (fun x => wjk.weakGrad x i) HP),
          w22Size wjk wjkd ≤ C * (A + w12Size wb)) := by
  have hη2 (i : Fin 3) : ContDiff ℝ 2 (η i) :=
    (hη i).of_le (by norm_num)
  have hm (i : Fin 3) :=
    compactC2_mul_uniform_w22Size_le (hη2 i) (hcη i)
  choose M hM hMb using hm
  obtain ⟨K, hK, hKb⟩ :=
    triple_localized_graph_H4_uniform_norm hχ hc hη hcη
  let B := M 0 + M 1 + M 2 + 1
  have hB : 0 < B := by
    dsimp [B]
    linarith [hM 0, hM 1, hM 2]
  refine ⟨K * B, mul_pos hK hB, ?_⟩
  intro Ω D hD hDΩ hDH f P v A hs h01 h12 wb hf he hP
  obtain ⟨wf, wfd, hf⟩ := hf
  have hA : 0 ≤ A := (w22Size_nonneg wf wfd).trans hf
  have hHP : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  let z (i : Fin 3) := compactC1MultiplyWitness hHP wf
    ((hη2 i).of_le (by norm_num)) (hcη i)
  let zd (i : Fin 3) (j : Fin 2) :=
    (compactC2MultiplyWitness_gradient_memW12 hHP wf
      (fun k => (wfd k).memW1p) (hη2 i) (hcη i) j).someWitness
  have hzb (i : Fin 3) : w22Size (z i) (zd i) ≤ M i * A :=
    (hMb i HP hHP (f ∘ euclideanGraphLift χ) wf wfd (z i) (zd i)).trans
      (mul_le_mul_of_nonneg_left hf (hM i).le)
  have hz0 :
      l2Size HP (fun x => η 0 x * f (euclideanGraphLift χ x)) ≤ M 0 * A :=
    (w12Size_value_le (z 0)).trans
      ((w22Size_first_le (z 0) (zd 0)).trans (hzb 0))
  have hz1 : w12Size (z 1) ≤ M 1 * A :=
    (w22Size_first_le (z 1) (zd 1)).trans (hzb 1)
  obtain ⟨wv, hreg, hreg2, hb⟩ :=
    hKb Ω D hD hDΩ hDH f P v hs h01 h12 wb
      (z 0).memLp (z 1) (z 2) (zd 2) he hP
  refine ⟨wv, hreg, hreg2, ?_⟩
  intro j wj k wjk wjkd
  apply (hb j wj k wjk wjkd).trans
  have hw := w12Size_nonneg wb
  have hsum :
      l2Size HP (fun x => η 0 x * f (euclideanGraphLift χ x)) +
          w12Size (z 1) + w22Size (z 2) (zd 2) + w12Size wb ≤
        B * (A + w12Size wb) := by
    dsimp [B]
    nlinarith [hzb 2, hM 0, hM 1, hM 2]
  exact (mul_le_mul_of_nonneg_left hsum hK.le).trans_eq (by ring)

end RadialPower.Residual.Spatial
