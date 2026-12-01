import NecessaryActualTightness

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.LocalDefects

/-- Extended-real limsup does not assign a finite default to an unbounded
tail sequence. No global mass bound is assumed in this conversion. -/
theorem epsilon_tail_of_extended_limsup {a : ℝ → ℕ → ℝ}
    (ht : Tendsto (fun K => Filter.limsup (fun n => ENNReal.ofReal (a K n)) atTop)
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, a K n ≤ ε := by
  intro ε hε
  have hh := ht.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨K,hK,hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and hh).exists
  refine ⟨K,hK,(eventually_lt_of_limsup_lt hsmall).mono ?_⟩
  intro n hn
  exact ((ENNReal.ofReal_lt_ofReal_iff hε).mp hn).le

namespace PositiveLocalSequence
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {D : PlanarPDE.Domain}

def ExtendedOrdinaryTightness (s : PositiveLocalSequence D) : Prop :=
  Tendsto (fun K : ℝ => Filter.limsup (fun n => ENNReal.ofReal
    (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, s.f n x+s.g n x)) atTop)
    atTop (𝓝 0)

theorem ordinary_tightness_of_extended (s : PositiveLocalSequence D)
    (ht : s.ExtendedOrdinaryTightness) : s.OrdinaryTightness :=
  epsilon_tail_of_extended_limsup ht

end PositiveLocalSequence
end RadialPower.LocalDefects
