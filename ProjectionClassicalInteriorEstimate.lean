import ProjectionLocalGraphClassicalEstimate
import ProjectionRigidClassicalEstimate
import ProjectionClassicalInteriorPatch
import ProjectionClassicalReturnEstimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- A genuine quantitative interior patch follows from the proved nested
cutoff H4 estimate with zero graph after translating the center to height one.
All constants and the compact original forcing region precede the actual
data and variational solution. The returned bounds concern its actual jets. -/
theorem original_interior_classical_uniform_estimate {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {x : V} (hx : x∈Ω)
    {q : ℝ} (hq : 2<q) :
    ∃ U : Set V,IsOpen U ∧ x∈U ∧ U⊆Ω ∧
      ∃ K : Set V,IsCompact K ∧ ∃ C : ℝ,0<C ∧
        ∀ f P : V → ℝ,ContDiff ℝ 2 f → ∀ M : ℝ,0≤M →
          (∀ y∈K,∀ n : ℕ,n≤2 → ‖iteratedFDeriv ℝ n f y‖≤M) →
          ProjectionWeak.IsH01Poisson Ω f P → ∀ hw : DeGiorgi.MemW1pWitness 2 P Ω,
          ∃ v : V → ℝ,Continuous v ∧ ContDiffOn ℝ 2 v (closure Ω∩U) ∧
            (v =ᵐ[volume.restrict (Ω∩U)] P) ∧
            (∀ y∈closure Ω∩U,∀ n : ℕ,n≤2 →
              ‖iteratedFDerivWithin ℝ n v (closure Ω∩U) y‖≤C*(M+w12Size hw)) ∧
            (∀ y∈closure Ω∩U,∀ z∈closure Ω∩U,∀ n : ℕ,n≤2 →
              ‖iteratedFDerivWithin ℝ n v (closure Ω∩U) y-
                iteratedFDerivWithin ℝ n v (closure Ω∩U) z‖≤
                C*(M+w12Size hw)*dist y z^(1-2/q)) := by
  classical
  let c : V := coordinatesToPlane (0,1)
  let T := Rigid.chart (LinearIsometryEquiv.refl ℝ V) (x-c)
  let S := T ⁻¹' Ω
  have hTc : T c=x := by change c+(x-c)=x; abel
  have hS : IsOpen S := hΩ.preimage T.continuous
  have hT : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hcS : c∈S∩UpperHalfPlane :=
    ⟨by change T c∈Ω; rwa [hTc],by norm_num [c,coordinatesToPlane]⟩
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp (hS.inter hT) c hcS
  have hzero : ContDiff ℝ 4 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hzc : HasCompactSupport (fun _ : ℝ => (0 : ℝ)) := by simp [HasCompactSupport]
  have hlocal : ∀ y∈ball c R,y∈euclideanGraphLift (fun _=>0) ⁻¹' S ↔ y∈UpperHalfPlane := by
    intro y hy
    rw [euclideanGraphLift_zero]
    exact iff_of_true (hball hy).1 (hball hy).2
  have hc : 0≤c 1 := by norm_num [c,coordinatesToPlane]
  obtain ⟨r,hr,hrR,ηb,η,hηb,hηbc,hηbs,hηb1,hη,hηc,hηs,hη1,K,hK,hKe,A,hA,hAb⟩ :=
    local_graph_uniform_classical_original_energy_bound hS
      (Rigid.chart_preimage_bounded _ _ hΩb) hzero hzc hR hlocal hc hq
  have hrs : 0<r/128 := by positivity
  have hsrR : r/128<R := by linarith
  have hdom : ∀ y∈ball c R,T y∈Ω ↔ 0<y 1 := by
    intro y hy
    exact iff_of_true (hball hy).1 (hball hy).2
  obtain ⟨hunique,B,hB,hBb⟩ := classical_domain_patch_return_uniform T
    (Rigid.chart_contDiff _ _) (Rigid.chart_symm_contDiff _ _) hc hrs hsrR hdom hq
  let U := T '' ball c (r/128)
  have hUΩ : U⊆Ω := by
    rintro y ⟨z,hz,rfl⟩
    exact (hball (ball_subset_ball hsrR.le hz)).1
  refine ⟨U,T.isOpenMap _ isOpen_ball,⟨c,mem_ball_self hrs,hTc⟩,hUΩ,
    T '' K,hK.image T.continuous,2*(B*A),by positivity,?_⟩
  intro f P hf M hM hb hP hw
  have hfb := Rigid.chart_forcing_jet_bounds (LinearIsometryEquiv.refl ℝ V) (x-c) hf hb
  obtain ⟨_,v,hv,hva,hbound⟩ := hAb (f∘T) (P∘T) hfb.1 M hM hfb.2
    (Rigid.isH01Poisson_comp_chart _ _ hΩ hP) (Rigid.pullbackWitness _ _ hw)
  have hae : v =ᵐ[volume.restrict (ball c (r/128)∩UpperHalfPlane)] P∘T := by
    simpa only [euclideanGraphLift_zero,Function.comp_id] using hva
  have hz : EqOn v (fun _=>0) (closedBall c (r/128)∩{y : V | y 1=0}) := by
    intro y hy
    have hyu : 0<y 1 := (hball (closedBall_subset_ball hsrR hy.1)).2
    exact False.elim ((ne_of_gt hyu) hy.2)
  have hout := classical_original_patch T (Rigid.chart_contDiff _ _)
    (Rigid.chart_symm_contDiff _ _) (Rigid.chart_measurePreserving _ _) hΩ
    hc hrs hsrR hdom hv hbound.1 hae hz
  have hh := Rigid.pullbackWitness_w12Size_le (LinearIsometryEquiv.refl ℝ V) (x-c) hw
  have hmono : A*(M+w12Size (Rigid.pullbackWitness (LinearIsometryEquiv.refl ℝ V) (x-c) hw)) ≤
      2*A*(M+w12Size hw) := by nlinarith [w12Size_nonneg hw]
  have hreturn := hBb v (2*A*(M+w12Size hw))
    (mul_nonneg (by positivity) (add_nonneg hM (w12Size_nonneg hw))) (hbound.mono hmono)
  have hjets := hreturn.iterated_jets hunique
  refine ⟨v∘T.symm,hout.1,hout.2.1,hout.2.2.1,?_,?_⟩
  · simpa only [mul_assoc,mul_comm,mul_left_comm] using hjets.1
  · simpa only [mul_assoc,mul_comm,mul_left_comm] using hjets.2

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
