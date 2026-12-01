import LinearCompactHessianEven
import LinearWholePlaneH2Embedding
import LinearSecondWeakExponentGeneral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace RadialPower.ProjectedLinear
open DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual compact Poisson solution has genuine first and second
weak derivatives at the higher exponent, retaining its original gradient. -/
theorem compact_poisson_second_weak_even (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))]
    {u f : E → ℝ} (K : Set E)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0)
    (hf : MemLp f (2*n : ℕ) volume)
    (hp : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * Laplacian.laplacian φ x) = -(∫ x, f x * φ x)) :
    ∃ wp : DeGiorgi.MemW1pWitness (2*n : ℕ) u univ,
      wp.weakGrad = w.weakGrad ∧
      ∀ i : Fin 2, DeGiorgi.MemW1p (2*n : ℕ) (fun x => wp.weakGrad x i) univ := by
  obtain ⟨wp,hgrad⟩ := wholePlane_compactH2_even_first n hn hK hu w wd
  obtain ⟨C,_,hb⟩ := compact_poisson_hessian_even_bound n hn
  refine ⟨wp,hgrad,?_⟩
  intro i
  rw [hgrad]
  have hwi : DeGiorgi.MemW1pWitness (2*n : ℕ) (fun x => w.weakGrad x i) univ := {
    memLp := by simpa only [hgrad] using wp.weakGrad_component_memLp i
    weakGrad := (wd i).weakGrad
    weakGrad_component_memLp := fun j => by
      simpa only [Measure.restrict_univ] using (hb K w wd hK hu hf hp i j).1
    isWeakGrad := (wd i).isWeakGrad }
  exact hwi.memW1p

/-- Genuine W2,2n membership, rather than only C1 or H2 regularity. -/
theorem compact_poisson_memW2_even (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))]
    {u f : E → ℝ} (K : Set E)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0)
    (hf : MemLp f (2*n : ℕ) volume)
    (hp : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * Laplacian.laplacian φ x) = -(∫ x, f x * φ x)) :
    MemWkp 2 (2*n : ℕ) u univ := by
  obtain ⟨wp,_,hw⟩ := compact_poisson_second_weak_even n hn K w wd hK hu hf hp
  apply MemWkp.of_weakGrad_memWkp (k := 1) (Fact.out : (1:ℝ≥0∞) ≤ (2*n : ℕ)) isOpen_univ wp
  intro i
  exact MemWkp.one_iff_memW1p.mpr (hw i)

/-- On each bounded open subdomain, actual even-exponent source data
give every finite W2,r space through genuine exponent descent. -/
theorem compact_poisson_memW2_all_finite_on_bounded
    {u f : E → ℝ} (K : Set E)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0)
    (hf : ∀ n : ℕ, 1 ≤ n → MemLp f (2*n : ℕ) volume)
    (hp : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * Laplacian.laplacian φ x) = -(∫ x, f x * φ x))
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {r : ℝ} (hr : 1 < r) : MemWkp 2 (ENNReal.ofReal r) u Ω := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  obtain ⟨n,hn⟩ := exists_nat_gt r
  have hn1 : 1 ≤ n := by exact_mod_cast (hr.trans hn).le
  let : Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*n by omega)⟩
  obtain ⟨wp,_,hs⟩ := compact_poisson_second_weak_even n hn1 K w wd hK hu (hf n hn1) hp
  let v := DeGiorgi.MemW1pWitness.restrict hΩ (subset_univ Ω) wp
  have hv : ∀ i : Fin 2, DeGiorgi.MemW1p (2*n : ℕ) (fun x => v.weakGrad x i) Ω := by
    intro i
    exact (DeGiorgi.MemW1pWitness.restrict hΩ (subset_univ Ω) (hs i).someWitness).memW1p
  apply second_weak_derivatives_mono_exponent hΩ v hv
  · simpa using ENNReal.ofReal_le_ofReal hr.le
  · have hrn : r ≤ ((2*n : ℕ):ℝ) := by
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      linarith
    simpa using ENNReal.ofReal_le_ofReal hrn

/-- In particular, an actual continuous compact source has every required
finite exponent; the conclusion does not assume higher weak derivatives. -/
theorem compact_continuous_poisson_memW2_all_finite_on_bounded
    {u f : E → ℝ} (K : Set E)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hp : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * Laplacian.laplacian φ x) = -(∫ x, f x * φ x))
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {r : ℝ} (hr : 1 < r) : MemWkp 2 (ENNReal.ofReal r) u Ω :=
  compact_poisson_memW2_all_finite_on_bounded K w wd hK hu
    (fun _ _ => hf.memLp_of_hasCompactSupport hfc) hp hΩ hΩb hr

end RadialPower.ProjectedLinear
