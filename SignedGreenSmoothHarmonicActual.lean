import SignedGreenDyadicSmoothing
import ProjectionClassicalHarmonicReplacement
import ProjectionPoissonAETransfer
import ProjectionHarmonicLiftingNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.SignedGreen
open RadialPower.ProjectionWeak RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem smooth_weak_harmonic_congr_ae {Ω : Set E} {u v : E → ℝ}
    (hu : IsWeakHarmonic Ω u) (ha : u =ᵐ[volume.restrict Ω] v) :
    IsWeakHarmonic Ω v := by
  refine ⟨(witnessOfAE (DeGiorgi.MemW1p.someWitness hu.1) ha).memW1p,?_⟩
  intro w φ hφ wφ
  exact hu.2 (witnessOfAE w ha.symm) φ hφ wφ

theorem smooth_classical_harmonic_replacement_exists {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {g : E → ℝ} (hg : ContDiff ℝ 4 g) :
    ∃ H : E → ℝ, IsWeakHarmonic Ω H ∧
      DeGiorgi.MemH01 (fun x => H x-g x) Ω ∧
      ContDiffOn ℝ 2 H (closure Ω) ∧ HarmonicOnNhd H Ω ∧ EqOn H g (frontier Ω) := by
  obtain ⟨u,hu,ht,_⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hΩb
    (hg.of_le (by norm_num))
  obtain ⟨H,hH,ha,hb,hh,_⟩ := finite_C4_classical_harmonic_replacement hΩ hΩb hgraph hg hu ht
  refine ⟨H,smooth_weak_harmonic_congr_ae hu ha.symm,?_,hH,hh,hb⟩
  exact memH01_of_ae ht (ha.symm.mono (fun x hx => by change u x-g x=H x-g x; rw [hx]))

theorem harmonic_absolute_bound {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u : E → ℝ}
    (hu : ContinuousOn u (closure Ω)) (hH : HarmonicOnNhd u Ω)
    {B : ℝ} (hb : ∀ x ∈ frontier Ω, |u x| ≤ B) :
    ∀ x ∈ closure Ω, |u x| ≤ B := by
  have hpos := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    hΩb.isCompact_closure hu.upperSemicontinuousOn
    (fun x hx => (hH x (hΩ.interior_eq ▸ hx)).1)
    (fun x hx => le_of_eq ((hH x (hΩ.interior_eq ▸ hx)).2.eq_of_nhds).symm)
    (fun x hx => (le_abs_self _).trans (hb x hx))
  have hneg := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    hΩb.isCompact_closure hu.neg.upperSemicontinuousOn
    (fun x hx => (hH x (hΩ.interior_eq ▸ hx)).1.neg)
    (fun x hx => by
      rw [laplacian_neg,Pi.neg_apply,(hH x (hΩ.interior_eq ▸ hx)).2.eq_of_nhds]
      norm_num)
    (fun x hx => (neg_le_abs _).trans (hb x hx))
  intro x hx
  have hn := hneg x hx
  change -u x ≤ B at hn
  exact abs_le.mpr ⟨by linarith,hpos x hx⟩

theorem harmonic_smoothing_increment_bounds {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∀ (N : E → ℝ), ContDiff ℝ 1 N →
      ∀ ε B H α : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ B → 0 ≤ H → 0 ≤ α → α ≤ 1 →
      (∀ y, |N y| ≤ B) →
      (∀ y ∈ closedBall (0 : E) (R+1), ∀ z ∈ closedBall (0 : E) (R+1),
        ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α) →
      ∀ U V : E → ℝ, ContDiffOn ℝ 2 U (closure Ω) → ContDiffOn ℝ 2 V (closure Ω) →
      HarmonicOnNhd U Ω → HarmonicOnNhd V Ω →
      EqOn U (mollified N ε) (frontier Ω) → EqOn V (mollified N (ε/2)) (frontier Ω) →
      (∀ x ∈ closure Ω, |U x-V x| ≤ 2*H*ε^α*ε) ∧
      ∀ j : ℕ, j ≤ 2 →
        (∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ j (U-V) (closure Ω) x‖ ≤ C*(B+H)*ε^α*ε⁻¹^3) ∧
        ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
          ‖iteratedFDerivWithin ℝ j (U-V) (closure Ω) x-iteratedFDerivWithin ℝ j (U-V) (closure Ω) y‖
            ≤ C*(B+H)*ε^α*ε⁻¹^3*dist x y^β := by
  obtain ⟨K,hK,A,hA,hAb⟩ := finite_C4_uniform_harmonic_lifting_bound hΩ hΩb hgraph hβ hβ1
  obtain ⟨R,hR,hRb⟩ := (hK.union hΩb.isCompact_closure).isBounded.subset_closedBall_lt 0 (0 : E)
  obtain ⟨D,hD,hDb⟩ := smoothingIncrement_four_jets
  refine ⟨R,A*D,hR,mul_pos hA hD,fun N hN ε B H α hε hε1 hB hH hα hα1 hNb hh U V hU hV hUH hVH hUb hVb => ?_⟩
  have hRΩ (x : E) (hx : x ∈ closure Ω) : ‖x‖ ≤ R := by
    simpa only [mem_closedBall_zero_iff] using hRb (Or.inr hx)
  have hRK (x : E) (hx : x ∈ K) : ‖x‖ ≤ R := by
    simpa only [mem_closedBall_zero_iff] using hRb (Or.inl hx)
  have hUV : HarmonicOnNhd (U-V) Ω := fun x hx => (hUH x hx).sub (hVH x hx)
  have hbUV : EqOn (U-V) (smoothingIncrement N ε) (frontier Ω) := by
    intro x hx
    simp only [Pi.sub_apply,smoothingIncrement,hUb hx,hVb hx]
  refine ⟨harmonic_absolute_bound hΩ hΩb (hU.sub hV).continuousOn hUV ?_,?_⟩
  · intro x hx
    change |(U-V) x| ≤ _
    rw [hbUV hx]
    exact smoothingIncrement_value hN hε hε1 hH hα hh (hRΩ x (frontier_subset_closure hx))
  · have hf : ContDiff ℝ 4 (smoothingIncrement N ε) :=
      (smoothingIncrement_contDiff hN.continuous hε).of_le (by norm_cast)
    have hres := hAb _ hf (D*(B+H)*ε^α*ε⁻¹^3) (by positivity)
      (fun x hx j hj => hDb N hN R ε B H α hε hε1 hB hH hα hα1 hNb hh x (hRK x hx) j hj)
      (U-V) (hU.sub hV) hUV hbUV
    simpa only [mul_assoc] using hres

end RadialPower.SignedGreen

