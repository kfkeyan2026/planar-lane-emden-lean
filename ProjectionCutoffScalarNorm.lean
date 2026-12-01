import ProjectionCompactHigherNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The scalar localization source, with genuine coefficient derivatives. -/
def cutoffScalarSource (a : Fin 2 → E → ℝ) (f u : E → ℝ) (G : E → E) (x : E) : ℝ :=
  f x-2*(a 0 x*G x 0+a 1 x*G x 1)-
    (fderiv ℝ (a 0) x (EuclideanSpace.single 0 1)*u x+
     fderiv ℝ (a 1) x (EuclideanSpace.single 1 1)*u x)

theorem cutoffScalarSource_uniform_w12Size_le
    {a : Fin 2 → E → ℝ} (ha : ∀ i, ContDiff ℝ 2 (a i))
    (hac : ∀ i, HasCompactSupport (a i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (u f : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
      (wf : DeGiorgi.MemW1pWitness 2 f Ω),
      ∃ z : DeGiorgi.MemW1pWitness 2 (cutoffScalarSource a f u w.weakGrad) Ω,
        w12Size z ≤ C*(w12Size wf+w22Size w wd) := by
  have ha1 (i : Fin 2) : ContDiff ℝ 1 (a i) := (ha i).of_le (by norm_num)
  have hd (i : Fin 2) : ContDiff ℝ 1
      (fun x => fderiv ℝ (a i) x (EuclideanSpace.single i 1)) :=
    ((ha i).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hb (i : Fin 2) := compactC1MultiplyWitness_uniform_w12Size_le (ha1 i) (hac i)
  have he (i : Fin 2) := compactC1MultiplyWitness_uniform_w12Size_le (hd i)
    ((hac i).fderiv_apply (𝕜 := ℝ) _)
  choose A hA hAb using hb
  choose B hB hBb using he
  have hA0 := hA 0
  have hA1 := hA 1
  have hB0 := hB 0
  have hB1 := hB 1
  refine ⟨1+2*(A 0+A 1)+B 0+B 1,by positivity,?_⟩
  intro Ω hΩ u f w wd wf
  let wa (i : Fin 2) := compactC1MultiplyWitness hΩ (wd i) (ha1 i) (hac i)
  let wb (i : Fin 2) := compactC1MultiplyWitness hΩ w (hd i) ((hac i).fderiv_apply (𝕜 := ℝ) _)
  let z0 := (wf.add (((wa 0).add (wa 1)).smul (-2))).add (((wb 0).add (wb 1)).smul (-1))
  have heq : (fun x => (f x+(-2)*(a 0 x*w.weakGrad x 0+a 1 x*w.weakGrad x 1))+
      (-1)*(fderiv ℝ (a 0) x (EuclideanSpace.single 0 1)*u x+
        fderiv ℝ (a 1) x (EuclideanSpace.single 1 1)*u x))
      =ᵐ[volume.restrict Ω] cutoffScalarSource a f u w.weakGrad := by
    filter_upwards [] with x
    dsimp [cutoffScalarSource]
    ring
  let z := ProjectionWeak.witnessCongrAE z0 heq
  refine ⟨z,?_⟩
  rw [w12Size_congr_ae hΩ z z0 heq.symm]
  have hfa (i : Fin 2) := (hAb i Ω hΩ _ (wd i)).trans
    (mul_le_mul_of_nonneg_left (w22Size_partial_le w wd i) (hA i).le)
  have hfb (i : Fin 2) := (hBb i Ω hΩ _ w).trans
    (mul_le_mul_of_nonneg_left (w22Size_first_le w wd) (hB i).le)
  have hs1 := w12Size_add_le (wa 0) (wa 1)
  have hs2 := w12Size_add_le (wb 0) (wb 1)
  have hm1 := w12Size_smul_le ((wa 0).add (wa 1)) (-2)
  have hm2 := w12Size_smul_le ((wb 0).add (wb 1)) (-1)
  norm_num at hm1 hm2
  have hs3 := w12Size_add_le wf (((wa 0).add (wa 1)).smul (-2))
  have hs4 := w12Size_add_le (wf.add (((wa 0).add (wa 1)).smul (-2)))
    (((wb 0).add (wb 1)).smul (-1))
  have h0 := hfa 0
  have h1 := hfa 1
  have h2 := hfb 0
  have h3 := hfb 1
  have hw := w22Size_nonneg w wd
  have hf := w12Size_nonneg wf
  dsimp [z0]
  nlinarith

theorem cutoffScalarSource_uniform_w22Size_le
    {a : Fin 2 → E → ℝ} (ha : ∀ i, ContDiff ℝ 3 (a i))
    (hac : ∀ i, HasCompactSupport (a i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (u f : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
      (wdd : ∀ i j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) Ω)
      (wf : DeGiorgi.MemW1pWitness 2 f Ω)
      (wfd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => wf.weakGrad x i) Ω),
      ∃ z : DeGiorgi.MemW1pWitness 2 (cutoffScalarSource a f u w.weakGrad) Ω,
      ∃ zd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => z.weakGrad x i) Ω,
        w22Size z zd ≤ C*(w22Size wf wfd+w22Size w wd+∑i : Fin 2,w22Size (wd i) (wdd i)) := by
  have ha2 (i : Fin 2) : ContDiff ℝ 2 (a i) := (ha i).of_le (by norm_num)
  have hd (i : Fin 2) : ContDiff ℝ 2
      (fun x => fderiv ℝ (a i) x (EuclideanSpace.single i 1)) :=
    ((ha i).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hb (i : Fin 2) := compactC2MultiplyWitness_uniform_w22Size_le (ha2 i) (hac i)
  have he (i : Fin 2) := compactC2MultiplyWitness_uniform_w22Size_le (hd i)
    ((hac i).fderiv_apply (𝕜 := ℝ) _)
  choose A hA hAb using hb
  choose B hB hBb using he
  have hA0 := hA 0
  have hA1 := hA 1
  have hB0 := hB 0
  have hB1 := hB 1
  refine ⟨1+2*(A 0+A 1)+B 0+B 1,by positivity,?_⟩
  intro Ω hΩ u f w wd wdd wf wfd
  let wa (i : Fin 2) := compactC1MultiplyWitness hΩ (wd i) ((ha2 i).of_le (by norm_num)) (hac i)
  let wb (i : Fin 2) := compactC1MultiplyWitness hΩ w ((hd i).of_le (by norm_num))
    ((hac i).fderiv_apply (𝕜 := ℝ) _)
  let wad (i j : Fin 2) := (compactC2MultiplyWitness_gradient_memW12 hΩ (wd i)
    (fun k => (wdd i k).memW1p) (ha2 i) (hac i) j).someWitness
  let wbd (i j : Fin 2) := (compactC2MultiplyWitness_gradient_memW12 hΩ w
    (fun k => (wd k).memW1p) (hd i) ((hac i).fderiv_apply (𝕜 := ℝ) _) j).someWitness
  let z0 := (wf.add (((wa 0).add (wa 1)).smul (-2))).add (((wb 0).add (wb 1)).smul (-1))
  let z0d (j : Fin 2) := ((wfd j).add (((wad 0 j).add (wad 1 j)).smul (-2))).add
    (((wbd 0 j).add (wbd 1 j)).smul (-1))
  have heq : (fun x => (f x+(-2)*(a 0 x*w.weakGrad x 0+a 1 x*w.weakGrad x 1))+
      (-1)*(fderiv ℝ (a 0) x (EuclideanSpace.single 0 1)*u x+
        fderiv ℝ (a 1) x (EuclideanSpace.single 1 1)*u x))
      =ᵐ[volume.restrict Ω] cutoffScalarSource a f u w.weakGrad := by
    filter_upwards [] with x
    dsimp [cutoffScalarSource]
    ring
  let z := ProjectionWeak.witnessCongrAE z0 heq
  refine ⟨z,z0d,?_⟩
  rw [w22Size_congr_ae hΩ z z0d z0 z0d heq.symm]
  have hfa (i : Fin 2) := hAb i Ω hΩ _ (wd i) (wdd i) (wad i)
  have hfb (i : Fin 2) := hBb i Ω hΩ _ w wd (wbd i)
  have hs1 := w22Size_add_le (wa 0) (wad 0) (wa 1) (wad 1)
  have hs2 := w22Size_add_le (wb 0) (wbd 0) (wb 1) (wbd 1)
  have hm1 := w22Size_smul_le ((wa 0).add (wa 1)) (fun j => (wad 0 j).add (wad 1 j)) (-2)
  have hm2 := w22Size_smul_le ((wb 0).add (wb 1)) (fun j => (wbd 0 j).add (wbd 1 j)) (-1)
  norm_num at hm1 hm2
  have hs3 := w22Size_add_le wf wfd (((wa 0).add (wa 1)).smul (-2))
    (fun j => ((wad 0 j).add (wad 1 j)).smul (-2))
  have hs4 := w22Size_add_le (wf.add (((wa 0).add (wa 1)).smul (-2)))
    (fun j => (wfd j).add (((wad 0 j).add (wad 1 j)).smul (-2)))
    (((wb 0).add (wb 1)).smul (-1)) (fun j => ((wbd 0 j).add (wbd 1 j)).smul (-1))
  have h0 := hfa 0
  have h1 := hfa 1
  have h2 := hfb 0
  have h3 := hfb 1
  have hw := w22Size_nonneg w wd
  have hf := w22Size_nonneg wf wfd
  have hw0 := w22Size_nonneg (wd 0) (wdd 0)
  have hw1 := w22Size_nonneg (wd 1) (wdd 1)
  simp only [Fin.sum_univ_two]
  dsimp [z0,z0d]
  nlinarith

end RadialPower.ProjectionBoundaryRegularity
