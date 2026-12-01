import ProjectionTripleCutoffGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The original finite-C4 chart and original Poisson equation construct the
entire three-step bootstrap. No transformed PDE or higher Sobolev hypothesis
is supplied. The only remaining solution size is the actual outer W1 size. -/
theorem finite_C4_uniform_H4_original_source_norm {Ω V : Set EuclideanPlane}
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
              (∀ j : Fin 2,MemW2 (fun x => wv.weakGrad x j) HalfPlane) ∧
              (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane)
                (k : Fin 2),MemW2 (fun x => wj.weakGrad x k) HalfPlane) ∧
              (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane)
                (k : Fin 2) (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) HalfPlane)
                (wjkd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => wjk.weakGrad x i) HalfPlane),
                w22Size wjk wjkd ≤ C*(M+w12Size wb)) := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,ηb,hηb,hηbc,hηbs,hηb1,hbaseP⟩ :=
    finite_C4_uniform_boundary_cutoff hΩ hV hI hψ hc hbase hgraph
  obtain ⟨η,D,hη,hηc,hD,hDr,hηs,hηD,h01,h12,hη2one⟩ :=
    fixed_three_cutoff_geometry (coordinatesToPlane (c,0)) hr
  have hη4 (i : Fin 3) : ContDiff ℝ 4 (η i) := (hη i).of_le (by norm_cast)
  obtain ⟨C,hC,hCb⟩ := triple_localized_graph_H4_original_source_bound hχ hχc hη4 hηc
  let K := euclideanGraphLift χ '' Metric.closedBall (coordinatesToPlane (c,0)) R
  have hK : IsCompact K := (isCompact_closedBall (coordinatesToPlane (c,0)) R).image
    (euclideanGraphLift_contDiff hχ).continuous
  have hrball : Metric.ball (coordinatesToPlane (c,0)) r ⊆
      Metric.ball (coordinatesToPlane (c,0)) R := Metric.ball_subset_ball hrR.le
  have hDS (i : Fin 3) : D i ⊆ euclideanGraphLift χ ⁻¹' Ω := by
    intro x hx
    exact (hlocal x (hrball (hDr i hx).1)).mpr (hDr i hx).2
  have hDT (i : Fin 3) : D i ⊆ HalfPlane := (hDr i).trans inter_subset_right
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,ηb,η 2,
    hηb,hηbc,hηbs,hηb1,hη 2,hηc 2,hηs 2,hη2one,K,hK,rfl,C,hC,?_⟩
  intro f P hf M hM hb hP
  obtain ⟨hwb,hebase⟩ := hbaseP P hP.1
  let wb : DeGiorgi.MemW1pWitness 2 (graphCutoffProfile Ω χ ηb P) HalfPlane := hwb.1.someWitness
  have hsrc (i : Fin 3) (y : EuclideanPlane)
      (hy : y ∈ euclideanGraphLift χ '' tsupport (η i)) :
      ∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M := by
    apply hb y
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,Metric.ball_subset_closedBall (hrball (hηs i hx)),rfl⟩
  have hLP (i : Fin 3) : LocalizedGraphPoisson Ω HalfPlane χ (η i) f P :=
    compact_C2_localized_graph_poisson hΩ hΩb hT (hχ.of_le (by norm_num)) hχc
      (hη i) (hηc i) (fun x hx => hlocal x (hrball (hηs i hx))) hf.continuous hP
  have heD : EqOn (graphCutoffProfile Ω χ ηb P) (P ∘ euclideanGraphLift χ) (D 0) :=
    hebase.mono (hDr 0)
  obtain ⟨wv,hreg,hreg2,hbound⟩ := hCb Ω D hD hDS hDT f P _ hf M hM hsrc
    hηD h01 h12 wb heD hLP
  refine ⟨?_,wb,wv,hreg,hreg2,hbound⟩
  apply graphCutoffProfile_eqOn_of_one
  · intro x hx
    have hsmall : Metric.ball (coordinatesToPlane (c,0)) (r/64) ⊆
        Metric.ball (coordinatesToPlane (c,0)) r := Metric.ball_subset_ball (by linarith)
    exact (hlocal x (hrball (hsmall hx.1))).mpr hx.2
  · exact hη2one.mono inter_subset_left

end RadialPower.ProjectionBoundaryGeometry
