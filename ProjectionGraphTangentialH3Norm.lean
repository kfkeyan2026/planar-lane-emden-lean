import ProjectionSobolevH2Norm
import ProjectionGraphCommutatorNorm
import ProjectionGraphH3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem l2Size_sub_le {Ω : Set E} {f g : E → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    l2Size Ω (fun x => f x-g x) ≤ l2Size Ω f+l2Size Ω g := by
  simpa only [sub_eq_add_neg,l2Size,eLpNorm_neg,Pi.neg_apply] using l2Size_add_le hf hg.neg

theorem sobolev_forcing_l2Size_le {Ω : Set E} {g : E → ℝ} {F : E → E}
    (hg : MemLp g 2 (volume.restrict Ω))
    (wF : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => F x j) Ω) :
    l2Size Ω (fun x => g x-∑ j : Fin 2, (wF j).weakGrad x j) ≤
      l2Size Ω g+w12Size (wF 0)+w12Size (wF 1) := by
  have hs := l2Size_add_le ((wF 0).weakGrad_component_memLp 0)
    ((wF 1).weakGrad_component_memLp 1)
  have hd := l2Size_sub_le hg (((wF 0).weakGrad_component_memLp 0).add
    ((wF 1).weakGrad_component_memLp 1))
  simp only [Pi.add_apply] at hd
  simp only [Fin.sum_univ_two]
  have h0 := w12Size_partial_le (wF 0) 0
  have h1 := w12Size_partial_le (wF 1) 1
  calc
    _ ≤ l2Size Ω g + (l2Size Ω (fun x => (wF 0).weakGrad x 0)+
      l2Size Ω (fun x => (wF 1).weakGrad x 1)) := hd.trans (add_le_add le_rfl hs)
    _ ≤ l2Size Ω g + (w12Size (wF 0)+w12Size (wF 1)) :=
      add_le_add le_rfl (add_le_add h0 h1)
    _ = _ := by ring

/-- The tangential third derivatives satisfy a common genuine W12 bound.
The constant is fixed by compact finite-C3 graph data before all solutions. -/
theorem compact_graph_tangential_H3_estimate {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 3 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u UpperHalfPlane →
      ∀ (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
        (wg : DeGiorgi.MemW1pWitness 2 g UpperHalfPlane),
      (∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
        (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
          ∫ x in UpperHalfPlane, g x*φ x) →
      ∀ (wt : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x 0) UpperHalfPlane)
        (i : Fin 2) (wti : DeGiorgi.MemW1pWitness 2 (fun x => wt.weakGrad x i) UpperHalfPlane),
        w12Size wti ≤ C * (w12Size w+w12Size wg) := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  obtain ⟨B,hB,hBb⟩ := compact_graph_poisson_H2_w12_estimate hχ2 hc
  obtain ⟨K,hK,hKb⟩ := graph_tangential_commutator_w12_estimate hχ hc
  let C : ℝ := B*(B+1+4*K*B)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u g hu w wg heq wt i wti
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  let S := w12Size w+w12Size wg
  have h2 := compact_graph_poisson_H2 hχ2 hc hu w wg.memLp heq
  let wG (j : Fin 2) := (h2 j).someWitness
  have hG (j : Fin 2) : w12Size (wG j) ≤ B*S :=
    (hBb hu w wg.memLp heq j (wG j)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (w12Size_value_le wg)) hB.le)
  have hF := graph_tangential_commutator_memW12 hΩ hχ hc h2
  let wF (j : Fin 2) := (hF j).someWitness
  have hFb (j : Fin 2) : w12Size (wF j) ≤ 2*K*B*S := by
    have hh := hKb UpperHalfPlane hΩ w.weakGrad wG j (wF j)
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add (hG 0) (hG 1)) hK.le)
    nlinarith only [hh']
  have hA : ContDiff ℝ 1 (graphCoefficientField χ) := graphCoefficientField_contDiff hχ2
  obtain ⟨M,_,_,_,_,hM,_,_⟩ := compact_C2_graph_coefficient_bounds hχ2 hc
  obtain ⟨D,_,hD⟩ := compact_C2_graph_partial_bound hχ2 hc
  have heqt := differentiated_variational_equation hΩ hA hM hD w wt wg wF heq
  have hscalar := sobolev_forcing_scalar_reduction hΩ wt wF
    (wg.weakGrad_component_memLp 0) heqt
  have hsource := sobolev_forcing_l2Size_le (wg.weakGrad_component_memLp 0) wF
  have hsource' : l2Size UpperHalfPlane
      (fun x => wg.weakGrad x 0-∑ j : Fin 2, (wF j).weakGrad x j) ≤
      (1+4*K*B)*S := by
    have hg0 : l2Size UpperHalfPlane (fun x => wg.weakGrad x 0) ≤ S :=
      (w12Size_partial_le wg 0).trans (le_add_of_nonneg_left (w12Size_nonneg w))
    calc
      _ ≤ S+2*K*B*S+2*K*B*S :=
        hsource.trans (add_le_add (add_le_add hg0 (hFb 0)) (hFb 1))
      _ = _ := by ring
  have hwt : w12Size wt ≤ B*S :=
    (hBb hu w wg.memLp heq 0 wt).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (w12Size_value_le wg)) hB.le)
  have hut := compact_graph_poisson_tangential_memH01 hχ2 hc hu w wg.memLp heq
  have ht := hBb hut wt hscalar.1 hscalar.2 i wti
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (add_le_add hwt hsource') hB.le)
  calc
    _ ≤ B*(B*S+(1+4*K*B)*S) := ht'
    _ = C*S := by dsimp [C]; ring

end RadialPower.ProjectionBoundaryRegularity
