import ProjectionSobolevNorm
import ProjectionGraphH2Estimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem l2Size_vector_le_components {Ω : Set E} {G : E → E}
    (hG : MemLp G 2 (volume.restrict Ω)) :
    l2Size Ω G ≤ ∑ i : Fin 2, l2Size Ω (fun x => G x i) := by
  have h0 := (hG.eval_piLp 0).norm
  have h1 := (hG.eval_piLp 1).norm
  have hb := l2Size_le_mul hG (h0.add h1) (C := (1 : ℝ)) (by
    filter_upwards [] with x
    have heq : G x = EuclideanSpace.single 0 (G x 0)+EuclideanSpace.single 1 (G x 1) := by
      ext i
      fin_cases i <;> simp
    have hn := norm_add_le (EuclideanSpace.single 0 (G x 0) : E)
      (EuclideanSpace.single 1 (G x 1))
    rw [← heq] at hn
    simp only [PiLp.norm_single] at hn
    change ‖G x‖ ≤ 1 * ‖‖G x 0‖+‖G x 1‖‖
    rw [one_mul,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hn)
  have hs := l2Size_add_le h0 h1
  simp only [one_mul] at hb
  refine hb.trans (hs.trans_eq ?_)
  simp only [Fin.sum_univ_two,l2Size,eLpNorm_norm]

theorem w12Size_gradient_le {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) : l2Size Ω w.weakGrad ≤ w12Size w :=
  (l2Size_vector_le_components w.weakGrad_memLp).trans
    (le_add_of_nonneg_left (l2Size_nonneg _ _))

/-- The actual H2 estimate controls any actual first-gradient witness in W12,
with its constant fixed by the graph before the solution and the source. -/
theorem compact_graph_poisson_H2_w12_estimate {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u UpperHalfPlane →
      ∀ (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane),
      MemLp g 2 (volume.restrict UpperHalfPlane) →
      (∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
        (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
          ∫ x in UpperHalfPlane, g x*φ x) →
      ∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) UpperHalfPlane),
        w12Size wj ≤ C * (w12Size w+l2Size UpperHalfPlane g) := by
  obtain ⟨C,hC,hb⟩ := compact_graph_poisson_H2_estimate hχ hc
  refine ⟨1+2*C,by positivity,?_⟩
  intro u g hu w hg heq j wj
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hh (i : Fin 2) : l2Size UpperHalfPlane (fun x => wj.weakGrad x i) ≤
      C*(w12Size w+l2Size UpperHalfPlane g) := by
    obtain ⟨G,hG,hd,hn⟩ := hb hu w hg heq i j
    have heqG := hd.ae_eq hΩ (wj.isWeakGrad i)
      (hG.locallyIntegrable (by norm_num))
      ((wj.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    rw [← l2Size_congr_ae heqG]
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (add_nonneg
      (l2Size_nonneg _ _) (l2Size_nonneg _ _)))] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left
      (add_le_add (w12Size_gradient_le w) le_rfl) hC.le)
  have h0 := hh 0
  have h1 := hh 1
  have hv := w12Size_partial_le w j
  have hgn := l2Size_nonneg UpperHalfPlane g
  change l2Size UpperHalfPlane (fun x => w.weakGrad x j)+
    ∑ i : Fin 2, l2Size UpperHalfPlane (fun x => wj.weakGrad x i) ≤ _
  simp only [Fin.sum_univ_two]
  nlinarith

end RadialPower.ProjectionBoundaryRegularity
