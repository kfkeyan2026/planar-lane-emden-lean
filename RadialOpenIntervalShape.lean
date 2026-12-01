import RadialEntireMassBounded

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology

namespace RadialShooting

theorem open_symmetric_interval_shape {J : Set ℝ} (h0 : (0:ℝ) ∈ J)
    (ho : IsOpen J) (hc : OrdConnected J) (hb : BddAbove J)
    (hs : ∀ x : ℝ, -x ∈ J ↔ x ∈ J) :
    0 < sSup J ∧ J = Ioo (-sSup J) (sSup J) := by
  have hlt : ∀ x ∈ J, x < sSup J := by
    intro x hx
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨c,hxc,hcb⟩ := exists_between hab.2
    have hcJ : c ∈ J := hsub ⟨hab.1.trans hxc,hcb⟩
    exact hxc.trans_le (le_csSup hb hcJ)
  refine ⟨hlt 0 h0,?_⟩
  have hnonneg : ∀ x : ℝ, 0 ≤ x → x < sSup J → x ∈ J := by
    intro x hx hxS
    obtain ⟨b,hbJ,hxb⟩ := exists_lt_of_lt_csSup ⟨0,h0⟩ hxS
    exact hc.out h0 hbJ ⟨hx,hxb.le⟩
  ext x
  constructor
  · intro hx
    exact ⟨by linarith [hlt (-x) ((hs x).mpr hx)],hlt x hx⟩
  · intro hx
    rcases le_or_gt 0 x with hxp | hxn
    · exact hnonneg x hxp hx.2
    · exact (hs x).mp (hnonneg (-x) (by linarith) (by linarith [hx.1]))

end RadialShooting

#print axioms RadialShooting.open_symmetric_interval_shape
