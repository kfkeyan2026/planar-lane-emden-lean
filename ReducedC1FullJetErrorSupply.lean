import ReducedC1ForceOperatorError

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem forceCircleJet_component_bounds (J:ForceCircleJet) :
    |J.1.1|≤‖J‖ ∧ |J.1.2|≤‖J‖ ∧ ‖J.2.1‖≤‖J‖ ∧ ‖J.2.2‖≤‖J‖ := by
  exact ⟨(norm_fst_le J.1).trans (norm_fst_le J),
    (norm_snd_le J.1).trans (norm_fst_le J),
    (norm_fst_le J.2).trans (norm_snd_le J),
    (norm_snd_le J.2).trans (norm_snd_le J)⟩

/-- A full value/gradient jet and its genuine configuration CLM supply all
six kinds of input in the stress/energy estimate. No derivative convergence
is inferred merely from scalar directional derivatives. -/
theorem full_circle_jet_error_supply {X:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p B δ D:ℝ} (hp:0<p) (hB:0≤B) (hδ:0≤δ) (hBD:B+δ≤D)
    (F L:ForceCircleJet) (DF DL:X→L[ℝ]ForceCircleJet)
    (hL:‖L‖≤B) (hDL:‖DL‖≤B)
    (he:‖p • F-L‖≤δ) (heD:‖p • DF-DL‖≤δ) :
    (‖p • F.2.1-L.2.1‖≤δ ∧ ‖p • F.2.2-L.2.2‖≤δ) ∧
    (∀v,‖v‖≤1 → ‖p • (DF v).2.1-(DL v).2.1‖≤δ ∧
      ‖p • (DF v).2.2-(DL v).2.2‖≤δ) ∧
    (‖p • F.2.2‖≤D ∧ ‖L.2.1‖≤D) ∧
    (∀v,‖v‖≤1 → ‖(DL v).2.1‖≤D ∧ ‖p • (DF v).2.2‖≤D) ∧
    (|F.1.1|≤D/p ∧ |F.1.2|≤D/p) ∧
    (∀v,‖v‖≤1 → |(DF v).1.1|≤D/p ∧ |(DF v).1.2|≤D/p) := by
  have hBD' : B≤D := (le_add_of_nonneg_right hδ).trans hBD
  have hD : 0≤D := hB.trans hBD'
  have hscaled : ‖p • F‖≤D := by
    calc
      _ = ‖(p • F-L)+L‖ := by rw [sub_add_cancel]
      _ ≤ ‖p • F-L‖+‖L‖ := norm_add_le _ _
      _ ≤ δ+B := add_le_add he hL
      _ ≤ D := by linarith
  have hscaledD : ‖p • DF‖≤D := by
    calc
      _ = ‖(p • DF-DL)+DL‖ := by rw [sub_add_cancel]
      _ ≤ ‖p • DF-DL‖+‖DL‖ := norm_add_le _ _
      _ ≤ δ+B := add_le_add heD hDL
      _ ≤ D := by linarith
  have hFn : ‖F‖≤D/p := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hscaled
    exact (le_div_iff₀ hp).mpr (by nlinarith)
  have hDFn : ‖DF‖≤D/p := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hscaledD
    exact (le_div_iff₀ hp).mpr (by nlinarith)
  have hunit (T:X→L[ℝ]ForceCircleJet) {C:ℝ} (hT:‖T‖≤C) (v:X) (hv:‖v‖≤1) :
      ‖T v‖≤C := by
    calc
      _ ≤ ‖T‖*‖v‖ := T.le_opNorm v
      _ ≤ ‖T‖*1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ C := by simpa using hT
  refine ⟨⟨(forceCircleJet_component_bounds (p • F-L)).2.2.1.trans he,
    (forceCircleJet_component_bounds (p • F-L)).2.2.2.trans he⟩,?_,
    ⟨(forceCircleJet_component_bounds (p • F)).2.2.2.trans hscaled,
      (forceCircleJet_component_bounds L).2.2.1.trans (hL.trans hBD')⟩,?_,
    ⟨(forceCircleJet_component_bounds F).1.trans hFn,
      (forceCircleJet_component_bounds F).2.1.trans hFn⟩,?_⟩
  · intro v hv
    have hh := hunit (p • DF-DL) heD v hv
    exact ⟨(forceCircleJet_component_bounds ((p • DF-DL) v)).2.2.1.trans hh,
      (forceCircleJet_component_bounds ((p • DF-DL) v)).2.2.2.trans hh⟩
  · intro v hv
    exact ⟨(forceCircleJet_component_bounds (DL v)).2.2.1.trans
        ((hunit DL hDL v hv).trans hBD'),
      (forceCircleJet_component_bounds ((p • DF) v)).2.2.2.trans
        (hunit (p • DF) hscaledD v hv)⟩
  · intro v hv
    exact ⟨(forceCircleJet_component_bounds (DF v)).1.trans (hunit DF hDFn v hv),
      (forceCircleJet_component_bounds (DF v)).2.1.trans (hunit DF hDFn v hv)⟩

end RadialPower.ReducedEquations
