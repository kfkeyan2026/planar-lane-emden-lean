import LinearNeumannLpBootstrap

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace RadialPower.ProjectedLinear

/-- The actual sum of two bounded coefficient/Hessian compositions. -/
def neumannPerturbation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S Q H10 H11 : Y →L[ℝ] Y) : Y →L[ℝ] Y :=
  S.comp H10 + Q.comp H11

theorem neumannPerturbation_norm_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (S Q H10 H11 : Y →L[ℝ] Y)
    {η K : ℝ} (hη : 0≤η)
    (hS : ‖S‖≤2*η) (hQ : ‖Q‖≤η^2)
    (h10 : ‖H10‖≤K) (h11 : ‖H11‖≤K) :
    ‖neumannPerturbation S Q H10 H11‖≤(2*η+η^2)*K := by
  calc
    ‖neumannPerturbation S Q H10 H11‖ ≤
        ‖S.comp H10‖+‖Q.comp H11‖ := norm_add_le _ _
    _ ≤ ‖S‖*‖H10‖+‖Q‖*‖H11‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (2*η)*K+η^2*K := add_le_add
      (mul_le_mul hS h10 (norm_nonneg H10) (by positivity))
      (mul_le_mul hQ h11 (norm_nonneg H11) (sq_nonneg η))
    _ = (2*η+η^2)*K := by ring

/-- A single numerical slope threshold controls both the L2 and Lp
 perturbations.  It is selected before either operator or datum. -/
theorem neumann_common_slope_threshold {K2 Kp : ℝ} (h2 : 0≤K2) (_hp : 0≤Kp) :
    ∃ η : ℝ, 0<η ∧ η≤1 ∧
      (2*η+η^2)*K2≤1/2 ∧ (2*η+η^2)*Kp≤1/2 := by
  let K := max K2 Kp
  have hK : 0≤K := le_trans h2 (le_max_left _ _)
  let η := 1/(12*(K+1))
  have hd : 0<12*(K+1) := by positivity
  have hη : 0<η := one_div_pos.mpr hd
  have hη1 : η≤1 := (div_le_iff₀ hd).2 (by dsimp [K]; linarith [le_max_left K2 Kp])
  have hs : 3*η*K≤1/2 := by
    have he : η*(12*(K+1))=1 := div_mul_cancel₀ 1 (ne_of_gt hd)
    nlinarith
  have hh : (2*η+η^2)*K≤1/2 := by
    have hsq : η^2≤η := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq hK
    nlinarith
  refine ⟨η,hη,hη1,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (le_max_left K2 Kp) (by positivity)) hh
  · exact le_trans (mul_le_mul_of_nonneg_left (le_max_right K2 Kp) (by positivity)) hh

/-- Compatibility of the actual two-composition perturbation is inherited
 from the actual coefficient and Hessian maps, term by term. -/
theorem neumannPerturbation_compatible
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1≤p)]
    (S2 Q2 H102 H112 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (Sp Qp H10p H11p : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (hS : ∀ (f2 : Lp ℝ 2 μ) (fp : Lp ℝ p μ),
      (f2:X→ℝ)=ᵐ[μ](fp:X→ℝ) → (S2 f2:X→ℝ)=ᵐ[μ](Sp fp:X→ℝ))
    (hQ : ∀ (f2 : Lp ℝ 2 μ) (fp : Lp ℝ p μ),
      (f2:X→ℝ)=ᵐ[μ](fp:X→ℝ) → (Q2 f2:X→ℝ)=ᵐ[μ](Qp fp:X→ℝ))
    (h10 : ∀ (f2 : Lp ℝ 2 μ) (fp : Lp ℝ p μ),
      (f2:X→ℝ)=ᵐ[μ](fp:X→ℝ) → (H102 f2:X→ℝ)=ᵐ[μ](H10p fp:X→ℝ))
    (h11 : ∀ (f2 : Lp ℝ 2 μ) (fp : Lp ℝ p μ),
      (f2:X→ℝ)=ᵐ[μ](fp:X→ℝ) → (H112 f2:X→ℝ)=ᵐ[μ](H11p fp:X→ℝ))
    (f2 : Lp ℝ 2 μ) (fp : Lp ℝ p μ) (hf : (f2:X→ℝ)=ᵐ[μ](fp:X→ℝ)) :
    (neumannPerturbation S2 Q2 H102 H112 f2:X→ℝ)=ᵐ[μ]
      (neumannPerturbation Sp Qp H10p H11p fp:X→ℝ) := by
  change ((S2 (H102 f2)+Q2 (H112 f2) : Lp ℝ 2 μ):X→ℝ)=ᵐ[μ]
    ((Sp (H10p fp)+Qp (H11p fp) : Lp ℝ p μ):X→ℝ)
  exact (Lp.coeFn_add _ _).trans
    (((hS _ _ (h10 f2 fp hf)).add (hQ _ _ (h11 f2 fp hf))).trans (Lp.coeFn_add _ _).symm)

/-- Higher integrability for a genuine L2 solution follows from actual
 coefficient/Hessian component bounds and cross-space compatibility.
 Neither the higher integrability nor a perturbation norm bound is assumed. -/
theorem small_slope_neumann_Lp_bootstrap
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ≥0∞} [Fact (1≤p)] {K2 Kp : ℝ} (h2 : 0≤K2) (hp : 0≤Kp) :
    ∃ η : ℝ, 0<η ∧ η≤1 ∧
    ∀ (S2 Q2 H102 H112 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
      (Sp Qp H10p H11p : Lp ℝ p μ →L[ℝ] Lp ℝ p μ),
      ‖S2‖≤2*η → ‖Q2‖≤η^2 → ‖H102‖≤K2 → ‖H112‖≤K2 →
      ‖Sp‖≤2*η → ‖Qp‖≤η^2 → ‖H10p‖≤Kp → ‖H11p‖≤Kp →
      (∀ (f2 : Lp ℝ 2 μ) (fp : Lp ℝ p μ),
        (f2:X→ℝ)=ᵐ[μ](fp:X→ℝ) →
        (neumannPerturbation S2 Q2 H102 H112 f2:X→ℝ)=ᵐ[μ]
        (neumannPerturbation Sp Qp H10p H11p fp:X→ℝ)) →
      ∀ (G2 : Lp ℝ 2 μ) (Gp : Lp ℝ p μ),
        (G2:X→ℝ)=ᵐ[μ](Gp:X→ℝ) →
        ∀ (F2 : Lp ℝ 2 μ), F2=G2+neumannPerturbation S2 Q2 H102 H112 F2 →
        ∃ Fp : Lp ℝ p μ, (F2:X→ℝ)=ᵐ[μ](Fp:X→ℝ) ∧
          Fp=Gp+neumannPerturbation Sp Qp H10p H11p Fp ∧
          ‖Fp‖≤2*‖Gp‖ ∧ MemLp (F2:X→ℝ) p μ ∧
          (eLpNorm (F2:X→ℝ) p μ).toReal≤2*‖Gp‖ := by
  obtain ⟨η,hη,hη1,hη2,hηp⟩ := neumann_common_slope_threshold h2 hp
  refine ⟨η,hη,hη1,?_⟩
  intro S2 Q2 H102 H112 Sp Qp H10p H11p hS2 hQ2 h102 h112 hSp hQp h10p h11p hc G2 Gp hG F2 hF
  have hn2 := (neumannPerturbation_norm_le S2 Q2 H102 H112 hη.le hS2 hQ2 h102 h112).trans hη2
  have hnp := (neumannPerturbation_norm_le Sp Qp H10p H11p hη.le hSp hQp h10p h11p).trans hηp
  exact compatible_neumann_Lp_bootstrap_half _ _ hn2 hnp hc G2 Gp hG F2 hF

end RadialPower.ProjectedLinear
