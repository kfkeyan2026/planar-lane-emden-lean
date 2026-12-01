import PaperFiniteSuperlevelCondition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter PlanarPDE
open scoped Topology
namespace PlanarArxiv.Concentration

theorem FiniteSuperlevelBelowOne.comp_tendsto {Ω:Set Plane} {S:Finset Plane}
    {w:ℕ→Plane→ℝ} (hf:FiniteSuperlevelBelowOne Ω S w) {M:ℝ}
    (hM:∀n,∀x∈Ω,w n x ≤ M) (hw:∀n,∀x∈Ω,0 ≤ w n x)
    (j:ℕ→ℕ) (hj:Tendsto j atTop atTop) :
    FiniteSuperlevelBelowOne Ω S (fun n=>w (j n)) := by
  intro K hK hKS hne
  obtain ⟨b,_hb,hb1,hsmall⟩ := finite_superlevel_uniform_below_one hf hM hK hKS
  have hbound (n:ℕ) : BddAbove (w (j n) '' (K∩Ω)) := by
    refine ⟨M,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hM _ x hx.2
  have hlow (n:ℕ) : 0 ≤ sSup (w (j n) '' (K∩Ω)) := by
    obtain ⟨x,hx⟩ := hne
    exact (hw _ x hx.2).trans (le_csSup (hbound n) ⟨x,hx,rfl⟩)
  have hupper : ∀ᶠn in atTop,sSup (w (j n) '' (K∩Ω)) ≤ b := by
    filter_upwards [hj.eventually hsmall] with n hn
    apply csSup_le (hne.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop hlow) hupper).trans_lt hb1

/-- An unbounded real sequence has a cofinal selection diverging to +∞.
This elementary selection also preserves all eventual exponent hypotheses. -/
theorem unbounded_real_sequence_cofinal {f:ℕ→ℝ} (hf:¬BddAbove (Set.range f)) :
    ∃j:ℕ→ℕ,Tendsto j atTop atTop ∧ Tendsto (fun n=>f (j n)) atTop atTop := by
  classical
  have hchoose (n:ℕ) : ∃j:ℕ,n ≤ j ∧ (n:ℝ)<f j := by
    obtain ⟨B,hB⟩ := ((Finset.range n).finite_toSet.image f).bddAbove
    obtain ⟨v,⟨j,rfl⟩,hj⟩ := not_bddAbove_iff.mp hf (max B (n:ℝ))
    refine ⟨j,?_,(le_max_right _ _).trans_lt hj⟩
    by_contra! hnj
    have hb := hB ⟨j,Finset.mem_range.mpr hnj,rfl⟩
    exact (not_lt_of_ge (hb.trans (le_max_left _ _))) hj
  choose j hj hfj using hchoose
  exact ⟨j,tendsto_atTop_mono hj tendsto_id,
    tendsto_atTop_mono (fun n=>(hfj n).le) tendsto_natCast_atTop_atTop⟩

end PlanarArxiv.Concentration
