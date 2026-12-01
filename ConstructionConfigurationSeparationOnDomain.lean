import Mathlib
import ConstructionPositiveConcentrationFamily

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter Metric
open scoped Topology

namespace RadialPower.CenterSelection

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem PositiveConcentrationFamily.distinct_on_domain_of_separated_center
    {N : Nat} {Ω : Set E} {k₀ k₁ : Real} {ξ ζ : Fin N → E}
    (F : PositiveConcentrationFamily Ω k₀ k₁ ξ)
    (G : PositiveConcentrationFamily Ω k₀ k₁ ζ)
    (i : Fin N) (hsep : ∀ j, ξ i ≠ ζ j) :
    ∃ Q : Real, F.P ≤ Q ∧ G.P ≤ Q ∧
      ∀ p : Real, Q ≤ p → ∀ κ : Icc k₀ k₁,
        ¬ Set.EqOn (F.U p κ) (G.U p κ) Ω := by
  classical
  have hgap : ∃ d : ℝ, 0 < d ∧ ∀ j, d ≤ ‖ξ i - ζ j‖ := by
    have aux : ∀ s : Finset (Fin N),
        ∃ d : ℝ, 0 < d ∧ ∀ j ∈ s, d ≤ ‖ξ i - ζ j‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          exact ⟨1, by norm_num, by simp⟩
      | @insert j s _ ih =>
          obtain ⟨d, hd, hds⟩ := ih
          have hj : 0 < ‖ξ i - ζ j‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (hsep j))
          refine ⟨min d ‖ξ i - ζ j‖, lt_min hd hj, ?_⟩
          intro l hl
          rcases Finset.mem_insert.mp hl with hlj | hls
          · subst l
            exact min_le_right _ _
          · exact le_trans (min_le_left _ _) (hds l hls)
    obtain ⟨d, hd, hds⟩ := aux Finset.univ
    exact ⟨d, hd, fun j => hds j (Finset.mem_univ j)⟩
  obtain ⟨d, hd, hdist⟩ := hgap
  let r : ℝ := d / 4
  have hr : 0 < r := by
    dsimp [r]
    positivity
  obtain ⟨Pf, hPf, hfc⟩ := F.centers_tendsto r hr
  obtain ⟨Pg, hPg, hgc⟩ := G.centers_tendsto r hr
  obtain ⟨b, hb, hlower⟩ := F.center_lower
  obtain ⟨Pe, C, hPe, hC, hdecay⟩ := G.exterior_decay r hr
  have hPfpos : 0 < Pf := lt_of_lt_of_le F.hP hPf
  have hPgpos : 0 < Pg := lt_of_lt_of_le G.hP hPg
  have hPepos : 0 < Pe := lt_of_lt_of_le G.hP hPe
  have hterm : 0 < 4 * C / b := by positivity
  let Q : ℝ := Pf + Pg + Pe + 1 + 4 * C / b
  have hQPf : Pf ≤ Q := by dsimp [Q]; linarith
  have hQPg : Pg ≤ Q := by dsimp [Q]; linarith
  have hQPe : Pe ≤ Q := by dsimp [Q]; linarith
  have hQt : 4 * C / b ≤ Q := by dsimp [Q]; linarith
  refine ⟨Q, le_trans hPf hQPf, le_trans hPg hQPg, ?_⟩
  intro p hQp κ heq
  have hpf : Pf ≤ p := le_trans hQPf hQp
  have hpg : Pg ≤ p := le_trans hQPg hQp
  have hpe : Pe ≤ p := le_trans hQPe hQp
  have hp : 0 < p := lt_of_lt_of_le hPfpos hpf
  let x : E := F.centers p κ i
  have hfx : dist (ξ i) x < r := by
    rw [dist_comm, dist_eq_norm]
    change ‖(F.centers p κ - ξ) i‖ < r
    exact lt_of_le_of_lt (norm_le_pi_norm _ i) (hfc p hpf κ)
  have hgx : ∀ j, dist (G.centers p κ j) (ζ j) < r := by
    intro j
    rw [dist_eq_norm]
    change ‖(G.centers p κ - ζ) j‖ < r
    exact lt_of_le_of_lt (norm_le_pi_norm _ j) (hgc p hpg κ)
  have haway : ∀ j, r ≤ ‖x - G.centers p κ j‖ := by
    intro j
    have hstatic : d ≤ dist (ξ i) (ζ j) := by
      simpa only [dist_eq_norm] using hdist j
    have htriangle :
        dist (ξ i) (ζ j) ≤
          dist (ξ i) x + dist x (G.centers p κ j) +
            dist (G.centers p κ j) (ζ j) := by
      calc
        dist (ξ i) (ζ j) ≤ dist (ξ i) x + dist x (ζ j) :=
          dist_triangle _ _ _
        _ ≤ dist (ξ i) x +
            (dist x (G.centers p κ j) +
              dist (G.centers p κ j) (ζ j)) :=
          add_le_add le_rfl (dist_triangle x (G.centers p κ j) (ζ j))
        _ = _ := by ring
    have hj := hgx j
    rw [← dist_eq_norm]
    dsimp [r] at hfx hj ⊢
    nlinarith
  have hxΩ : x ∈ Ω :=
    F.centers_inside p (le_trans hPf hpf) κ i
  have hx : x ∈ closure Ω := subset_closure hxΩ
  have hupper := hdecay p hpe κ x hx haway
  have htp : 4 * C / b ≤ p := le_trans hQt hQp
  have hmul : 4 * C ≤ p * b := (div_le_iff₀ hb).mp htp
  have hquot : C / p ≤ b / 4 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have hlow : b ≤ F.U p κ x :=
    hlower p (le_trans hPf hpf) κ i
  have hvalue : F.U p κ x = G.U p κ x := heq hxΩ
  have hsmall : G.U p κ x ≤ b / 4 :=
    le_trans (le_abs_self _) (le_trans hupper hquot)
  rw [hvalue] at hlow
  linarith

theorem PositiveConcentrationFamily.distinct_on_domain_of_range_ne
    {N : Nat} {Ω : Set E} {k₀ k₁ : Real} {ξ ζ : Fin N → E}
    (F : PositiveConcentrationFamily Ω k₀ k₁ ξ)
    (G : PositiveConcentrationFamily Ω k₀ k₁ ζ)
    (hne : Set.range ξ ≠ Set.range ζ) :
    ∃ Q : Real, F.P ≤ Q ∧ G.P ≤ Q ∧
      ∀ p : Real, Q ≤ p → ∀ κ : Icc k₀ k₁,
        ¬ Set.EqOn (F.U p κ) (G.U p κ) Ω := by
  classical
  have halt :
      (∃ i, ∀ j, ξ i ≠ ζ j) ∨ (∃ j, ∀ i, ζ j ≠ ξ i) := by
    by_contra hn
    push Not at hn
    obtain ⟨hξ, hζ⟩ := hn
    apply hne
    apply Set.Subset.antisymm
    · rintro x ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hξ i
      exact ⟨j, hj.symm⟩
    · rintro x ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hζ j
      exact ⟨i, hi.symm⟩
  rcases halt with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact F.distinct_on_domain_of_separated_center G i hi
  · obtain ⟨Q, hG, hF, hdistinct⟩ :=
      G.distinct_on_domain_of_separated_center F j hj
    refine ⟨Q, hF, hG, ?_⟩
    intro p hp κ heq
    exact hdistinct p hp κ (fun x hx => (heq hx).symm)

end RadialPower.CenterSelection
