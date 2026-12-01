import ProjectionSobolevNorm
import ProjectionCoordinateMultiplierHigher

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A finite size built from genuine first and second weak derivative witnesses. -/
def w22Size {Ω : Set E} {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω) : ℝ :=
  w12Size w + ∑ i : Fin 2, w12Size (wd i)

theorem weakGrad_component_congr_ae {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (z : DeGiorgi.MemW1pWitness 2 v Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) (i : Fin 2) :
    (fun x => w.weakGrad x i) =ᵐ[volume.restrict Ω] (fun x => z.weakGrad x i) := by
  have hd : DeGiorgi.HasWeakPartialDeriv i (fun x => w.weakGrad x i) v Ω := by
    intro φ hφ hc hs
    refine (integral_congr_ae ?_).trans (w.isWeakGrad i φ hφ hc hs)
    filter_upwards [huv] with x hx
    rw [hx]
  exact hd.ae_eq hΩ (z.isWeakGrad i)
    ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((z.weakGrad_component_memLp i).locallyIntegrable (by norm_num))

theorem w22Size_congr_ae {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    (z : DeGiorgi.MemW1pWitness 2 v Ω)
    (zd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => z.weakGrad x i) Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) : w22Size w wd = w22Size z zd := by
  unfold w22Size
  rw [w12Size_congr_ae hΩ w z huv]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact w12Size_congr_ae hΩ (wd i) (zd i) (weakGrad_component_congr_ae hΩ w z huv i)

theorem w22Size_nonneg {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω) :
    0 ≤ w22Size w wd :=
  add_nonneg (w12Size_nonneg w) (Finset.sum_nonneg (fun _ _ => w12Size_nonneg _))

theorem w22Size_first_le {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω) :
    w12Size w ≤ w22Size w wd :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => w12Size_nonneg _))

theorem w22Size_partial_le {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω) (i : Fin 2) :
    w12Size (wd i) ≤ w22Size w wd :=
  (Finset.single_le_sum (f := fun j : Fin 2 => w12Size (wd j))
    (fun _ _ => w12Size_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (w12Size_nonneg _))

theorem w22Size_add_le {Ω : Set E} {u v : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    (z : DeGiorgi.MemW1pWitness 2 v Ω)
    (zd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => z.weakGrad x i) Ω) :
    w22Size (w.add z) (fun i => (wd i).add (zd i)) ≤ w22Size w wd+w22Size z zd := by
  have hh := add_le_add (w12Size_add_le w z)
    (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => w12Size_add_le (wd i) (zd i)))
  convert! hh using 1
  simp only [w22Size,Finset.sum_add_distrib]
  ring

theorem w22Size_smul_le {Ω : Set E} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω) (c : ℝ) :
    w22Size (w.smul c) (fun i => (wd i).smul c) ≤ |c| * w22Size w wd := by
  have hh := add_le_add (w12Size_smul_le w c)
    (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => w12Size_smul_le (wd i) c))
  convert! hh using 1
  simp only [w22Size,← Finset.mul_sum,mul_add]

theorem coordinateCompactC2MultiplyWitness_uniform_w22Size_le
    {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hc : HasCompactSupport a) (j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (hΩ : IsOpen Ω) (u : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
      (wMd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2
        (fun x => (coordinateCompactC1MultiplyWitness hΩ w (ha.of_le (by norm_num)) hc j).weakGrad x i) Ω),
      w22Size (coordinateCompactC1MultiplyWitness hΩ w (ha.of_le (by norm_num)) hc j) wMd ≤
        C * w22Size w wd := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv a) := ha.deriv'
  obtain ⟨A,hA,hAb⟩ := coordinateCompactC1MultiplyWitness_uniform_w12Size_le ha1 hc j
  obtain ⟨B,hB,hBb⟩ := coordinateCompactC1MultiplyWitness_uniform_w12Size_le hd1 hc.deriv j
  refine ⟨3*A+2*B,by positivity,?_⟩
  intro Ω hΩ u w wd wMd
  have hpart (i : Fin 2) : w12Size (wMd i) ≤ (A+B)*w22Size w wd := by
    let wfirst := coordinateCompactC1MultiplyWitness hΩ (wd i) ha1 hc j
    let wsecond := coordinateCompactC1MultiplyWitness hΩ w hd1 hc.deriv j
    have hfirst : w12Size wfirst ≤ A*w12Size (wd i) := hAb Ω hΩ _ (wd i)
    have hsecond : w12Size wsecond ≤ B*w12Size w := hBb Ω hΩ _ w
    have hfi := hfirst.trans (mul_le_mul_of_nonneg_left (w22Size_partial_le w wd i) hA.le)
    have hse := hsecond.trans (mul_le_mul_of_nonneg_left (w22Size_first_le w wd) hB.le)
    by_cases hij : i=j
    · have he : w12Size (wMd i) = w12Size (wfirst.add wsecond) :=
        w12Size_congr_ae hΩ (wMd i) (wfirst.add wsecond) (by
          filter_upwards [] with x
          simp only [coordinateCompactC1MultiplyWitness_gradient,if_pos hij])
      rw [he]
      have hh := w12Size_add_le wfirst wsecond
      nlinarith only [hh,hfi,hse]
    · have he : w12Size (wMd i) = w12Size wfirst :=
        w12Size_congr_ae hΩ (wMd i) wfirst (by
          filter_upwards [] with x
          simp only [coordinateCompactC1MultiplyWitness_gradient,if_neg hij,zero_mul,add_zero])
      rw [he]
      nlinarith only [hfi,mul_nonneg hB.le (w22Size_nonneg w wd)]
  have hv := (hAb Ω hΩ u w).trans
    (mul_le_mul_of_nonneg_left (w22Size_first_le w wd) hA.le)
  have h0 := hpart 0
  have h1 := hpart 1
  unfold w22Size
  simp only [Fin.sum_univ_two]
  dsimp [w22Size] at hv h0 h1
  simp only [Fin.sum_univ_two] at hv h0 h1
  nlinarith only [hv,h0,h1]

end RadialPower.ProjectionBoundaryRegularity
