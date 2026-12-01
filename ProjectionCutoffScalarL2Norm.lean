import ProjectionCutoffScalarNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compactContinuous_multiplier_uniform_l2Size_le
    {a : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (f : E → ℝ),
      MemLp f 2 (volume.restrict Ω) →
      MemLp (fun x => a x*f x) 2 (volume.restrict Ω) ∧
        l2Size Ω (fun x => a x*f x) ≤ C*l2Size Ω f := by
  obtain ⟨K,hK⟩ := ha.bounded_above_of_compact_support hc
  refine ⟨max K 0+1,by positivity,?_⟩
  intro Ω f hf
  apply continuous_multiplier_memLp_l2Size_le ha (by positivity) _ hf
  intro x
  have hx : |a x| ≤ K := by simpa only [Real.norm_eq_abs] using hK x
  exact hx.trans (by have := le_max_left K 0; linarith)

theorem cutoffScalarSource_uniform_l2Size_le
    {a : Fin 2 → E → ℝ} (ha : ∀ i, ContDiff ℝ 1 (a i))
    (hac : ∀ i, HasCompactSupport (a i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (u f : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω),
      MemLp f 2 (volume.restrict Ω) →
      MemLp (cutoffScalarSource a f u w.weakGrad) 2 (volume.restrict Ω) ∧
        l2Size Ω (cutoffScalarSource a f u w.weakGrad) ≤
          C*(l2Size Ω f+w12Size w) := by
  have hd (i : Fin 2) : Continuous
      (fun x => fderiv ℝ (a i) x (EuclideanSpace.single i 1)) :=
    ((ha i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hb (i : Fin 2) := compactContinuous_multiplier_uniform_l2Size_le
    (ha i).continuous (hac i)
  have he (i : Fin 2) := compactContinuous_multiplier_uniform_l2Size_le
    (hd i) ((hac i).fderiv_apply (𝕜 := ℝ) _)
  choose A hA hAb using hb
  choose B hB hBb using he
  have hA0 := hA 0
  have hA1 := hA 1
  have hB0 := hB 0
  have hB1 := hB 1
  refine ⟨1+2*(A 0+A 1)+B 0+B 1,by positivity,?_⟩
  intro Ω u f w hf
  have haa (i : Fin 2) := hAb i Ω _ (w.weakGrad_component_memLp i)
  have hbb (i : Fin 2) := hBb i Ω _ w.memLp
  have hs1 := l2Size_add_le (haa 0).1 (haa 1).1
  have hs2 := l2Size_add_le (hbb 0).1 (hbb 1).1
  have hm1 := continuous_multiplier_memLp_l2Size_le (c := fun _ : E => (-2 : ℝ))
    continuous_const (by norm_num : (0 : ℝ) ≤ 2) (by intro x; norm_num)
    ((haa 0).1.add (haa 1).1)
  have hm2 := continuous_multiplier_memLp_l2Size_le (c := fun _ : E => (-1 : ℝ))
    continuous_const (by norm_num : (0 : ℝ) ≤ 1) (by intro x; norm_num)
    ((hbb 0).1.add (hbb 1).1)
  have hs3 := l2Size_add_le hf hm1.1
  have hs4 := l2Size_add_le (hf.add hm1.1) hm2.1
  have heq : cutoffScalarSource a f u w.weakGrad =
      (fun x => (f x+(-2)*(a 0 x*w.weakGrad x 0+a 1 x*w.weakGrad x 1))+
        (-1)*(fderiv ℝ (a 0) x (EuclideanSpace.single 0 1)*u x+
          fderiv ℝ (a 1) x (EuclideanSpace.single 1 1)*u x)) := by
    funext x
    dsimp [cutoffScalarSource]
    ring
  rw [heq]
  refine ⟨(hf.add hm1.1).add hm2.1,?_⟩
  have h0 := (haa 0).2.trans
    (mul_le_mul_of_nonneg_left (w12Size_partial_le w 0) hA0.le)
  have h1 := (haa 1).2.trans
    (mul_le_mul_of_nonneg_left (w12Size_partial_le w 1) hA1.le)
  have h2 := (hbb 0).2.trans
    (mul_le_mul_of_nonneg_left (w12Size_value_le w) hB0.le)
  have h3 := (hbb 1).2.trans
    (mul_le_mul_of_nonneg_left (w12Size_value_le w) hB1.le)
  have hw := w12Size_nonneg w
  have hfn := l2Size_nonneg Ω f
  simp only [Pi.add_def] at hm1 hm2 hs3 hs4
  nlinarith [hm1.2,hm2.2]

end RadialPower.ProjectionBoundaryRegularity
