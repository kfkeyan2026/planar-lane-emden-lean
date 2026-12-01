import NonlinearNormalizedSpatialSobolev
import NonlinearPhysicalScaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem HasActualW22Bound.smul {Ω : Set E} {f : E → ℝ} {D : ℝ}
    (h : HasActualW22Bound f Ω D) (c : ℝ) :
    HasActualW22Bound (fun x => c*f x) Ω (|c| * D) := by
  obtain ⟨w,wd,hb⟩ := h
  exact ⟨w.smul c,fun i => (wd i).smul c,
    (w22Size_smul_le w wd c).trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _))⟩

theorem HasActualW22Bound.mono {Ω : Set E} {f : E → ℝ} {D C : ℝ}
    (h : HasActualW22Bound f Ω D) (hle : D ≤ C) : HasActualW22Bound f Ω C := by
  obtain ⟨w,wd,hb⟩ := h
  exact ⟨w,wd,hb.trans hle⟩

/-- Literal positive-part physical source increment, including a possible
crossing of zero. The normalization retains the exact p/B factor. -/
theorem scaled_cell_source_increment {p B : ℝ} (hp : 0 < p) (hB : 0 < B) (z h : ℝ) :
    (max ((B/p)*(p+z)+h) 0)^p-(max ((B/p)*(p+z)) 0)^p =
      B^p*(powerSource p (z+(p/B)*h)-powerSource p z) := by
  have he : (B/p)*(p+z)+h=(B/p)*(p+(z+(p/B)*h)) := by
    field_simp
    ring
  rw [he,scaled_cell_power hp hB,scaled_cell_power hp hB]
  ring

/-- Both physical cells use the literal amplitude definitions. The exact
balances, rather than assumed scale factors, identify the source increments. -/
theorem actual_physical_source_increment_factors {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (L z w hV hU : ℝ) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    δ^2*((max ((B/p)*(p+z)+hV) 0)^p-(max ((B/p)*(p+z)) 0)^p) =
      (A/q)*(powerSource p (z+(p/B)*hV)-powerSource p z) ∧
    δ^2*((max ((A/q)*(q+w)+hU) 0)^q-(max ((A/q)*(q+w)) 0)^q) =
      (B/p)*(powerSource q (w+(q/A)*hU)-powerSource q w) := by
  dsimp only
  obtain ⟨hA,hB,hbalU,hbalV⟩ := actual_amplitude_balances hp hq L
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have heB : (Real.exp (-L))^2*(amplitudeV p q L)^p=amplitudeU p q L/q := by
    apply (eq_div_iff hq0.ne').mpr
    have hh := (div_eq_iff hA.ne').mp hbalU
    nlinarith [hh]
  have heA : (Real.exp (-L))^2*(amplitudeU p q L)^q=amplitudeV p q L/p := by
    apply (eq_div_iff hp0.ne').mpr
    have hh := (div_eq_iff hB.ne').mp hbalV
    nlinarith [hh]
  constructor
  · rw [scaled_cell_source_increment hp0 hB,←mul_assoc,heB]
  · rw [scaled_cell_source_increment hq0 hA,←mul_assoc,heA]

end RadialPower.Residual.Spatial
