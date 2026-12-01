import ProjectionFiniteBoundaryOriginalNorm
import ProjectionInnerCutoffNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- All genuine Sobolev sizes needed by the classical H4-to-C2 Holder bridge
are bounded by original forcing jets and the outer actual W1 size. -/
theorem finite_C4_uniform_fullH4_original_source_norm {Ω V : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ V)
    (hgraph : ∀ y ∈ V,y ∈ Ω ↔ ψ (y 0) < y 1) :
    ∃ s > 0,Metric.ball c s ⊆ I ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧ EqOn χ ψ (Metric.ball c s) ∧
      χ c = ψ c ∧ ∃ R > 0,
      (∀ x ∈ Metric.ball (coordinatesToPlane (c,0)) R,
        x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) ∧
      ∃ r > 0,r < R ∧ ∃ ηb η : EuclideanPlane → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ηb ∧ HasCompactSupport ηb ∧
        tsupport ηb ⊆ Metric.ball (coordinatesToPlane (c,0)) R ∧
        EqOn ηb (fun _ => 1) (Metric.ball (coordinatesToPlane (c,0)) r) ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (coordinatesToPlane (c,0)) r ∧
        EqOn η (fun _ => 1) (Metric.ball (coordinatesToPlane (c,0)) (r/64)) ∧
        ∃ K : Set EuclideanPlane,IsCompact K ∧
          K = euclideanGraphLift χ '' Metric.closedBall (coordinatesToPlane (c,0)) R ∧
          ∃ C > 0,∀ f P : EuclideanPlane → ℝ,ContDiff ℝ 2 f →
            ∀ M : ℝ,0 ≤ M → (∀ y ∈ K,∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M) →
            ProjectionWeak.IsH01Poisson Ω f P →
            EqOn (graphCutoffProfile Ω χ η P) (P ∘ euclideanGraphLift χ)
              (Metric.ball (coordinatesToPlane (c,0)) (r/64) ∩ HalfPlane) ∧
            ∃ wb : DeGiorgi.MemW1pWitness 2 (graphCutoffProfile Ω χ ηb P) HalfPlane,
            ∃ wv : DeGiorgi.MemW1pWitness 2 (graphCutoffProfile Ω χ η P) HalfPlane,
            ∃ wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x i) HalfPlane,
            ∃ wdd : ∀ i j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) HalfPlane,
            ∃ wddd : ∀ i j k : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => (wdd i j).weakGrad x k) HalfPlane,
              w22Size wv wd ≤ C*(M+w12Size wb) ∧
              (∀ i : Fin 2,w22Size (wd i) (wdd i) ≤ C*(M+w12Size wb)) ∧
              ∀ i j : Fin 2,w22Size (wdd i j) (wddd i j) ≤ C*(M+w12Size wb) := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,
    ηb,η,hηb,hηbc,hηbs,hηb1,hη,hηc,hηs,hη1,K,hK,hKe,C,hC,hCb⟩ :=
    finite_C4_uniform_H4_original_source_norm hΩ hΩb hV hI hψ hc hbase hgraph
  obtain ⟨A,hA,hAb⟩ := graphCutoffProfile_uniform_w12Size_le
    (hη.of_le (by norm_cast)) hηc
  let B := 1+3*A+5*C
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,
    ηb,η,hηb,hηbc,hηbs,hηb1,hη,hηc,hηs,hη1,K,hK,hKe,B,hB,?_⟩
  intro f P hf M hM hb hP
  obtain ⟨he,wb,wv,hreg,hreg2,hbound⟩ := hCb f P hf M hM hb hP
  let wd (i : Fin 2) := (hreg i).memW1p.someWitness
  choose wdd hwdd using fun i j : Fin 2 => hreg2 i (wd i) j
  let wddd (i j k : Fin 2) := (hwdd i j k).someWitness
  have hH (i j : Fin 2) : w22Size (wdd i j) (wddd i j) ≤ C*(M+w12Size wb) :=
    hbound i (wd i) j (wdd i j) (wddd i j)
  have hlow := hessianW22_control_lower_norms wv wd wdd wddd hH
  have hval : w12Size wv ≤ A*w12Size wb := hAb Ω χ ηb P (hηb1.mono hηs) wb wv
  have hwb := w12Size_nonneg wb
  have hN : 0 ≤ M+w12Size wb := add_nonneg hM hwb
  have hBC : C ≤ B := by dsimp [B]; linarith
  refine ⟨he,wb,wv,wd,wdd,wddd,?_,?_,?_⟩
  · apply hlow.1.trans
    dsimp [B]
    nlinarith
  · intro i
    apply (hlow.2 i).trans
    dsimp [B]
    nlinarith
  · intro i j
    exact (hH i j).trans (mul_le_mul_of_nonneg_right hBC hN)

end RadialPower.ProjectionBoundaryGeometry
