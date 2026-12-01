import LinearCompactH2Representatives

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem wholePlane_compact_W12_subcritical_memLp {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {f : E → ℝ} (hs : HasCompactSupport f)
    (w : DeGiorgi.MemW1pWitness 2 f univ) :
    MemLp f (ENNReal.ofReal (2*p/(2-p))) volume := by
  let W := hasCompactSupport_lowerExponentWitness isOpen_univ hp hp2 hs w
  have hu : AEStronglyMeasurable f volume := by
    simpa only [Measure.restrict_univ] using W.memLp.aestronglyMeasurable
  have hG : ∀ i : Fin 2, MemLp (fun x => W.weakGrad x i) (ENNReal.ofReal p) volume := by
    intro i
    simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp i
  obtain ⟨φ,hφs,hφc,_,hφf,hφg⟩ := DeGiorgi.exists_smooth_compactSupport_W1p_approx_univ hp W hs
  have hb := DeGiorgi.sobolev_of_approx (d := 2) hp.le hp2 hu
    (fun i => (hG i).aestronglyMeasurable) φ hφs hφc hφf hφg
  have hp' : 1 ≤ ENNReal.ofReal p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have hg := gradient_eLpNorm_le_coordinate_sum hp' hG
  refine ⟨hu,lt_of_le_of_lt hb ?_⟩
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply lt_of_le_of_lt hg
  exact ENNReal.add_lt_top.mpr ⟨(hG 0).eLpNorm_lt_top,(hG 1).eLpNorm_lt_top⟩

/-- Compact support, even only almost everywhere, upgrades a genuine
whole-plane W1,2 function to every finite higher Lq. -/
theorem wholePlane_ae_compact_W12_memLp {q : ℝ} (hq : 2 < q)
    {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 f univ)
    (hs : f =ᵐ[volume] K.indicator f) : MemLp f (ENNReal.ofReal q) volume := by
  have hs' : f =ᵐ[volume.restrict univ] K.indicator f := by
    simpa only [Measure.restrict_univ] using hs
  let W := sobolevRepresentativeWitness w hs'
  obtain ⟨hp,hp2,he⟩ := supercritical_exponent_choice hq
  have hm := wholePlane_compact_W12_subcritical_memLp hp hp2
    (compact_indicator_hasCompactSupport hK f) W
  rw [he] at hm
  exact (memLp_congr_ae hs).mpr hm

/-- This higher first-order witness uses exactly the original weak
gradient, with its higher integrability proved from the actual H2 data. -/
def wholePlane_compactH2_higherExponentWitness {q : ℝ} (hq : 2 < q)
    {K : Set E} (hK : IsCompact K) {u : E → ℝ}
    (hu : ∀ x, x ∉ K → u x = 0)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ) :
    DeGiorgi.MemW1pWitness (ENNReal.ofReal q) u univ := by
  have hs : u =ᵐ[volume] K.indicator u := by
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,hu x hx]
  refine {
    memLp := by simpa only [Measure.restrict_univ] using wholePlane_ae_compact_W12_memLp hq hK w hs
    weakGrad := w.weakGrad
    weakGrad_component_memLp := ?_
    isWeakGrad := w.isWeakGrad }
  intro i
  have hi : (fun x => w.weakGrad x i) =ᵐ[volume] K.indicator (fun x => w.weakGrad x i) :=
    compactH2First_ae K w hK hu i
  simpa only [Measure.restrict_univ] using wholePlane_ae_compact_W12_memLp hq hK (wd i) hi

theorem wholePlane_compactH2_higherExponentWitness_gradient {q : ℝ} (hq : 2 < q)
    {K : Set E} (hK : IsCompact K) {u : E → ℝ}
    (hu : ∀ x, x ∉ K → u x = 0)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ) :
    (wholePlane_compactH2_higherExponentWitness hq hK hu w wd).weakGrad = w.weakGrad := rfl

theorem wholePlane_compactH2_even_first (n : ℕ) (hn : 1 ≤ n)
    {K : Set E} (hK : IsCompact K) {u : E → ℝ}
    (hu : ∀ x, x ∉ K → u x = 0)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ) :
    ∃ wp : DeGiorgi.MemW1pWitness ((2*n : ℕ):ℝ≥0∞) u univ,
      wp.weakGrad = w.weakGrad := by
  by_cases he : n = 1
  · subst n
    exact ⟨w,rfl⟩
  · have hn2 : 2 ≤ n := by omega
    have hq : (2:ℝ) < (2*n : ℕ) := by
      have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
      norm_cast
      omega
    let v := wholePlane_compactH2_higherExponentWitness hq hK hu w wd
    refine ⟨{
      memLp := by simpa using v.memLp
      weakGrad := w.weakGrad
      weakGrad_component_memLp := ?_
      isWeakGrad := w.isWeakGrad },rfl⟩
    intro i
    have hg : v.weakGrad = w.weakGrad := rfl
    simpa only [hg,ENNReal.ofReal_natCast] using! v.weakGrad_component_memLp i

end RadialPower.ProjectedLinear
