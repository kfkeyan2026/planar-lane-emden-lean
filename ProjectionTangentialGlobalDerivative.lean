import ProjectionTangentialSecondDerivative
import ProjectionWeakMixedDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The actual H01 approximation theorem gives a full-space Sobolev witness
for zero extension, including its literal zero-extended gradient. -/
def zeroExtendedWitness {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemH01 u Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    DeGiorgi.MemW1pWitness 2 (Ω.indicator u) univ := by
  let wn : DeGiorgi.MemW1pWitness (ENNReal.ofReal (2 : ℝ)) u Ω := {
    memLp := by simpa using w.memLp
    weakGrad := w.weakGrad
    weakGrad_component_memLp := fun j => by simpa using w.weakGrad_component_memLp j
    isWeakGrad := w.isWeakGrad }
  let we := DeGiorgi.zeroExtendMemW1pWitnessP hΩ (by norm_num : (1 : ℝ) < 2)
    (by simpa using hu) wn
  exact {
    memLp := by simpa using we.memLp
    weakGrad := we.weakGrad
    weakGrad_component_memLp := fun j => by simpa using we.weakGrad_component_memLp j
    isWeakGrad := we.isWeakGrad }

@[simp] theorem zeroExtendedWitness_component {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemH01 u Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω) (x : E) (j : Fin d) :
    (zeroExtendedWitness hΩ hu w).weakGrad x j = Ω.indicator (fun y => w.weakGrad y j) x := rfl

/-- A genuine gradient difference estimate on a translation-invariant domain
constructs global tangential weak derivatives of every zero-extended gradient
component. Mixed commutation then supplies the full gradient of the tangential
component, including across the boundary. The PDE supplies hbound upstream. -/
theorem tangential_global_gradient_of_difference_bound {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (i : Fin d) (hΩa : ∀ h : ℝ, ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ h : ℝ, h ≠ 0 →
      l2Size Ω (fieldDifference (h • EuclideanSpace.single i 1) h w.weakGrad) ≤ M) :
    ∃ G : Fin d → E → ℝ, ∀ j : Fin d,
      MemLp (G j) 2 volume ∧
      DeGiorgi.HasWeakPartialDeriv i (G j) (Ω.indicator (fun x => w.weakGrad x j)) univ ∧
      DeGiorgi.HasWeakPartialDeriv j (G j) (Ω.indicator (fun x => w.weakGrad x i)) univ ∧
      DeGiorgi.HasWeakPartialDeriv j (G j) (fun x => w.weakGrad x i) Ω := by
  have hR (j : Fin d) : ∃ G : E → ℝ, MemLp G 2 volume ∧
      DeGiorgi.HasWeakPartialDeriv i G (Ω.indicator (fun x => w.weakGrad x j)) univ := by
    have hmem : MemLp (Ω.indicator (fun x => w.weakGrad x j)) 2 volume :=
      (memLp_indicator_iff_restrict hΩ.measurableSet).mpr (w.weakGrad_component_memLp j)
    have hb : ∀ h : ℝ, 0 < |h| → |h| ≤ 1 →
        eLpNorm (differenceQuotient i h (Ω.indicator (fun x => w.weakGrad x j))) 2 volume ≤
          ENNReal.ofReal M := by
      intro h hh _
      rw [differenceQuotient_indicator i h (hΩa h),eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet]
      have hDF := fieldDifference_memLp (hΩa h) w.weakGrad_memLp h
      refine (differenceQuotient_component_eLpNorm_le i j h w.weakGrad).trans ?_
      exact (ENNReal.le_ofReal_iff_toReal_le hDF.eLpNorm_ne_top hM).mpr (hbound h (abs_pos.mp hh))
    obtain ⟨G,hG,hD,_⟩ := RieszReconstruction.hasWeakPartialDeriv_of_differenceQuotient_uniform_bound_univ
      hmem i hM (by norm_num : (0 : ℝ) < 1) hb
    exact ⟨G,hG,hD⟩
  choose G hG hD using hR
  refine ⟨G,?_⟩
  intro j
  have hwi : DeGiorgi.HasWeakPartialDeriv i (Ω.indicator (fun x => w.weakGrad x i))
      (Ω.indicator u) univ := by
    simpa only [zeroExtendedWitness_component] using (zeroExtendedWitness hΩ hu w).isWeakGrad i
  have hwj : DeGiorgi.HasWeakPartialDeriv j (Ω.indicator (fun x => w.weakGrad x j))
      (Ω.indicator u) univ := by
    simpa only [zeroExtendedWitness_component] using (zeroExtendedWitness hΩ hu w).isWeakGrad j
  have hglobal := weak_mixed_partial_commute hwi hwj (hD j)
  refine ⟨hG j,hD j,hglobal,?_⟩
  have hlocal := hglobal.restrict hΩ (subset_univ Ω)
  intro φ hφ hc hs
  refine (integral_congr_ae ?_).trans (hlocal φ hφ hc hs)
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  rw [Set.indicator_of_mem hx]

end RadialPower.ProjectionBoundaryRegularity
