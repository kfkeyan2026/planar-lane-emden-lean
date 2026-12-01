import ProjectionQuantitativeMultiplier
import ProjectionGraphNormalHigher

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual L2 function size plus the sizes of its two actual weak partials. -/
def w12Size {Ω : Set E} {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) : ℝ :=
  l2Size Ω u + ∑ i : Fin 2, l2Size Ω (fun x => w.weakGrad x i)

theorem l2Size_congr_ae {Ω : Set E} {f g : E → ℝ}
    (h : f =ᵐ[volume.restrict Ω] g) : l2Size Ω f = l2Size Ω g :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

theorem w12Size_nonneg {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) : 0 ≤ w12Size w := by
  exact add_nonneg (l2Size_nonneg _ _) (Finset.sum_nonneg (fun _ _ => l2Size_nonneg _ _))

theorem w12Size_value_le {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) : l2Size Ω u ≤ w12Size w := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => l2Size_nonneg _ _))

theorem w12Size_partial_le {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (i : Fin 2) :
    l2Size Ω (fun x => w.weakGrad x i) ≤ w12Size w := by
  exact (Finset.single_le_sum (f := fun j : Fin 2 => l2Size Ω (fun x => w.weakGrad x j))
    (fun _ _ => l2Size_nonneg _ _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (l2Size_nonneg _ _))

theorem w12Size_witness_eq {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (w v : DeGiorgi.MemW1pWitness 2 u Ω) : w12Size w = w12Size v := by
  unfold w12Size
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact l2Size_congr_ae ((w.isWeakGrad i).ae_eq hΩ (v.isWeakGrad i)
    ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((v.weakGrad_component_memLp i).locallyIntegrable (by norm_num)))

theorem w12Size_congr_ae {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (z : DeGiorgi.MemW1pWitness 2 v Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) : w12Size w = w12Size z := by
  unfold w12Size
  rw [l2Size_congr_ae huv]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hd : DeGiorgi.HasWeakPartialDeriv i (fun x => w.weakGrad x i) v Ω := by
    intro φ hφ hc hs
    refine (integral_congr_ae ?_).trans (w.isWeakGrad i φ hφ hc hs)
    filter_upwards [huv] with x hx
    rw [hx]
  exact l2Size_congr_ae (hd.ae_eq hΩ (z.isWeakGrad i)
    ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((z.weakGrad_component_memLp i).locallyIntegrable (by norm_num)))

theorem w12Size_add_le {Ω : Set E} {u v : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (z : DeGiorgi.MemW1pWitness 2 v Ω) :
    w12Size (w.add z) ≤ w12Size w + w12Size z := by
  have hp (i : Fin 2) := l2Size_add_le (w.weakGrad_component_memLp i)
    (z.weakGrad_component_memLp i)
  have hv := l2Size_add_le w.memLp z.memLp
  change l2Size Ω (fun x => u x+v x)+
    ∑ i, l2Size Ω (fun x => w.weakGrad x i+z.weakGrad x i) ≤ _
  calc
    _ ≤ (l2Size Ω u+l2Size Ω v)+
      ∑ i, (l2Size Ω (fun x => w.weakGrad x i)+l2Size Ω (fun x => z.weakGrad x i)) :=
      add_le_add hv (Finset.sum_le_sum (fun i _ => hp i))
    _ = _ := by simp only [w12Size,Finset.sum_add_distrib]; ring

theorem w12Size_smul_le {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (c : ℝ) :
    w12Size (w.smul c) ≤ |c| * w12Size w := by
  have hv := (continuous_multiplier_memLp_l2Size_le continuous_const (abs_nonneg c)
    (fun _ : E => le_refl |c|) w.memLp).2
  have hp (i : Fin 2) := (continuous_multiplier_memLp_l2Size_le continuous_const
    (abs_nonneg c) (fun _ : E => le_refl |c|) (w.weakGrad_component_memLp i)).2
  change l2Size Ω (fun x => c*u x)+∑ i, l2Size Ω (fun x => c*w.weakGrad x i) ≤ _
  calc
    _ ≤ |c| * l2Size Ω u+∑ i, |c| * l2Size Ω (fun x => w.weakGrad x i) :=
      add_le_add hv (Finset.sum_le_sum (fun i _ => hp i))
    _ = _ := by rw [← Finset.mul_sum]; simp only [w12Size,mul_add]

theorem coordinateCompactC1MultiplyWitness_uniform_w12Size_le
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (hΩ : IsOpen Ω) (u : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω),
      w12Size (coordinateCompactC1MultiplyWitness hΩ w ha hc j) ≤ C * w12Size w := by
  obtain ⟨C,hC,hb⟩ := coordinateCompactC1MultiplyWitness_uniform_l2Size_le ha hc j
  refine ⟨3*C,by positivity,?_⟩
  intro Ω hΩ u w
  obtain ⟨hv,hp⟩ := hb Ω hΩ u w
  have h0 := hp 0
  have h1 := hp 1
  unfold w12Size
  simp only [Fin.sum_univ_two]
  have hu0 := l2Size_nonneg Ω u
  have hw0 := l2Size_nonneg Ω (fun x => w.weakGrad x 0)
  have hw1 := l2Size_nonneg Ω (fun x => w.weakGrad x 1)
  nlinarith

end RadialPower.ProjectionBoundaryRegularity
