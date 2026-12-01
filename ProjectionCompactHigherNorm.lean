import ProjectionCompactMultiplierNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compactC1_mul_uniform_w12Size_le
    {η : E → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (u : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω)
      (z : DeGiorgi.MemW1pWitness 2 (fun x => η x*u x) Ω),
      w12Size z ≤ C*w12Size w := by
  obtain ⟨C,hC,hb⟩ := compactC1MultiplyWitness_uniform_w12Size_le hη hc
  refine ⟨C,hC,?_⟩
  intro Ω hΩ u w z
  rw [w12Size_witness_eq hΩ z (compactC1MultiplyWitness hΩ w hη hc)]
  exact hb Ω hΩ u w

theorem compactC2_mul_uniform_w22Size_le
    {η : E → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (u : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
      (z : DeGiorgi.MemW1pWitness 2 (fun x => η x*u x) Ω)
      (zd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => z.weakGrad x i) Ω),
      w22Size z zd ≤ C*w22Size w wd := by
  obtain ⟨C,hC,hb⟩ := compactC2MultiplyWitness_uniform_w22Size_le hη hc
  refine ⟨C,hC,?_⟩
  intro Ω hΩ u w wd z zd
  let wm := compactC1MultiplyWitness hΩ w (hη.of_le (by norm_num)) hc
  let wmd (i : Fin 2) := (compactC2MultiplyWitness_gradient_memW12 hΩ w
    (fun j => (wd j).memW1p) hη hc i).someWitness
  rw [w22Size_congr_ae hΩ z zd wm wmd (Filter.Eventually.of_forall (fun _ => rfl))]
  exact hb Ω hΩ u w wd wmd

/-- Fixed compact C3 multipliers control every actual first product derivative
in W22 using only genuine third-order input witnesses. -/
theorem compactC3MultiplyWitness_gradient_uniform_w22Size_le
    {η : E → ℝ} (hη : ContDiff ℝ 3 η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (hΩ : IsOpen Ω) (u : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
      (wdd : ∀ i j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) Ω)
      (i : Fin 2)
      (z : DeGiorgi.MemW1pWitness 2
        (fun x => (compactC1MultiplyWitness hΩ w (hη.of_le (by norm_num)) hc).weakGrad x i) Ω)
      (zd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => z.weakGrad x j) Ω),
      w22Size z zd ≤ C*(w22Size w wd+∑ k : Fin 2, w22Size (wd k) (wdd k)) := by
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  have hd (i : Fin 2) : ContDiff ℝ 2
      (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) :=
    (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  obtain ⟨A,hA,hAb⟩ := compactC2MultiplyWitness_uniform_w22Size_le hη2 hc
  have hb (i : Fin 2) := compactC2MultiplyWitness_uniform_w22Size_le (hd i)
    (hc.fderiv_apply (𝕜 := ℝ) _)
  choose B hB hBb using hb
  have hB0 := hB 0
  have hB1 := hB 1
  refine ⟨A+B 0+B 1,by positivity,?_⟩
  intro Ω hΩ u w wd wdd i z zd
  let wa := compactC1MultiplyWitness hΩ (wd i) (hη2.of_le (by norm_num)) hc
  let wb := compactC1MultiplyWitness hΩ w ((hd i).of_le (by norm_num))
    (hc.fderiv_apply (𝕜 := ℝ) _)
  let wad (j : Fin 2) := (compactC2MultiplyWitness_gradient_memW12 hΩ (wd i)
    (fun k => (wdd i k).memW1p) hη2 hc j).someWitness
  let wbd (j : Fin 2) := (compactC2MultiplyWitness_gradient_memW12 hΩ w
    (fun k => (wd k).memW1p) (hd i) (hc.fderiv_apply (𝕜 := ℝ) _) j).someWitness
  have he : w22Size z zd = w22Size (wa.add wb) (fun j => (wad j).add (wbd j)) :=
    w22Size_congr_ae hΩ z zd (wa.add wb) (fun j => (wad j).add (wbd j))
      (Filter.Eventually.of_forall (fun _ => rfl))
  rw [he]
  have hfirst := hAb Ω hΩ _ (wd i) (wdd i) wad
  have hsecond := hBb i Ω hΩ _ w wd wbd
  have hs := w22Size_add_le wa wad wb wbd
  have hsum : w22Size (wd i) (wdd i) ≤ ∑ k : Fin 2, w22Size (wd k) (wdd k) :=
    Finset.single_le_sum (fun _ _ => w22Size_nonneg _ _) (Finset.mem_univ i)
  have hBi : B i ≤ B 0+B 1 := by
    simpa only [Fin.sum_univ_two] using
      (Finset.single_le_sum (f := B) (fun k _ => (hB k).le) (Finset.mem_univ i))
  have hu := w22Size_nonneg w wd
  have hg := Finset.sum_nonneg (s := Finset.univ)
    (fun (k : Fin 2) _ => w22Size_nonneg (wd k) (wdd k))
  have hAf := mul_le_mul_of_nonneg_left hsum hA.le
  have hBf := mul_le_mul_of_nonneg_right hBi hu
  nlinarith

end RadialPower.ProjectionBoundaryRegularity
