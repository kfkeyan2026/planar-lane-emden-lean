import ProjectionFiniteBoundaryFullNorm
import ProjectionGraphInitialNorm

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
are bounded by original forcing jets and the original-domain actual W1 size. No transformed norm is an input. -/
theorem finite_C4_uniform_fullH4_original_energy_norm {Ω V : Set EuclideanPlane}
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
            ∀ hw : DeGiorgi.MemW1pWitness 2 P Ω,
            EqOn (graphCutoffProfile Ω χ η P) (P ∘ euclideanGraphLift χ)
              (Metric.ball (coordinatesToPlane (c,0)) (r/64) ∩ HalfPlane) ∧
            ∃ wv : DeGiorgi.MemW1pWitness 2 (graphCutoffProfile Ω χ η P) HalfPlane,
            ∃ wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x i) HalfPlane,
            ∃ wdd : ∀ i j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) HalfPlane,
            ∃ wddd : ∀ i j k : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => (wdd i j).weakGrad x k) HalfPlane,
              w22Size wv wd ≤ C*(M+w12Size hw) ∧
              (∀ i : Fin 2,w22Size (wd i) (wdd i) ≤ C*(M+w12Size hw)) ∧
              ∀ i j : Fin 2,w22Size (wdd i j) (wddd i j) ≤ C*(M+w12Size hw) := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,
    ηb,η,hηb,hηbc,hηbs,hηb1,hη,hηc,hηs,hη1,K,hK,hKe,C,hC,hCb⟩ :=
    finite_C4_uniform_fullH4_original_source_norm hΩ hΩb hV hI hψ hc hbase hgraph
  obtain ⟨A,hA,hAb⟩ := compact_graph_initial_uniform_w12Size_le
    (hχ.of_le (by norm_num)) hχc (hηb.of_le (by norm_cast)) hηbc
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,
    ηb,η,hηb,hηbc,hηbs,hηb1,hη,hηc,hηs,hη1,K,hK,hKe,C*(1+A),by positivity,?_⟩
  intro f P hf M hM hb hP hw
  obtain ⟨he,wb,wv,wd,wdd,wddd,hv,hg,hH⟩ := hCb f P hf M hM hb hP
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨wb',hb'⟩ := hAb Ω HalfPlane hΩ hT P hP.1 hw
  have hbsize : w12Size wb ≤ A*w12Size hw := by
    rw [w12Size_witness_eq hT wb wb']
    exact hb'
  have hcomp : C*(M+w12Size wb) ≤ (C*(1+A))*(M+w12Size hw) := by
    calc
      _ ≤ C*(M+A*w12Size hw) := mul_le_mul_of_nonneg_left (by linarith [hbsize]) hC.le
      _ ≤ C*((1+A)*(M+w12Size hw)) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        have hn := w12Size_nonneg hw
        nlinarith
      _ = _ := by ring
  exact ⟨he,wv,wd,wdd,wddd,hv.trans hcomp,fun i => (hg i).trans hcomp,
    fun i j => (hH i j).trans hcomp⟩

end RadialPower.ProjectionBoundaryGeometry
