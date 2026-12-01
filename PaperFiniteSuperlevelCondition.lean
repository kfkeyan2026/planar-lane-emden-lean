import PaperFiniteSuperlevelSourceBudget

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- The literal strict limsup condition of Lemma 5.19, including observation
sets meeting the boundary and excluding only the prescribed finite set. -/
def FiniteSuperlevelBelowOne (Ω:Set E) (S:Finset E) (w:ℕ→E→ℝ) : Prop :=
  ∀K:Set E,IsCompact K→K⊆closure Ω\(S:Set E)→(K∩Ω).Nonempty→
    limsup (fun n=>sSup (w n '' (K∩Ω))) atTop<1

theorem finite_superlevel_uniform_below_one {Ω:Set E} {S:Finset E} {w:ℕ→E→ℝ}
    (hfinite:FiniteSuperlevelBelowOne Ω S w) {M:ℝ}
    (hM:∀n,∀x∈Ω,w n x≤M)
    {K:Set E} (hK:IsCompact K) (hKS:K⊆closure Ω\(S:Set E)) :
    ∃b:ℝ,0<b ∧ b<1 ∧ ∀ᶠn in atTop,∀x∈K∩Ω,w n x≤b := by
  classical
  by_cases hne:(K∩Ω).Nonempty
  · have hbound (n:ℕ) : BddAbove (w n '' (K∩Ω)):=by
      refine ⟨M,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact hM n x hx.2
    have hs (n:ℕ) : sSup (w n '' (K∩Ω))≤M:=by
      apply csSup_le (hne.image (w n))
      rintro _ ⟨x,hx,rfl⟩
      exact hM n x hx.2
    have hlim:=hfinite K hK hKS hne
    obtain ⟨b,hb,hb1⟩:=exists_between (max_lt (by norm_num : (0:ℝ)<1) hlim)
    have hb0:0<b:=(le_max_left _ _).trans_lt hb
    have hbs:limsup (fun n=>sSup (w n '' (K∩Ω))) atTop<b:=
      (le_max_right _ _).trans_lt hb
    have hbounded:atTop.IsBoundedUnder (·≤·) (fun n=>sSup (w n '' (K∩Ω))):=by
      refine ⟨M,?_⟩
      change ∀ᶠn in atTop,sSup (w n '' (K∩Ω))≤M
      exact Eventually.of_forall hs
    refine ⟨b,hb0,hb1,?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hbs hbounded] with n hn x hx
    exact (le_csSup (hbound n) ⟨x,hx,rfl⟩).trans hn.le
  · refine ⟨1/2,by norm_num,by norm_num,Eventually.of_forall ?_⟩
    intro n x hx
    exact (hne ⟨x,hx⟩).elim

end PlanarArxiv.Concentration
