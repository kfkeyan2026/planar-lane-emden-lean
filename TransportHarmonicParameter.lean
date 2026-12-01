import SignedGreenSmoothHarmonicActual

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.Transport

open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem harmonic_parameter_derivative_of_lifting_taylor
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ∃ K : Set E, IsCompact K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (F : ℝ → E → ℝ) (D : E → ℝ) (H : ℝ → E → ℝ) (t₀ : ℝ),
        (∀ t : ℝ, ContDiff ℝ 4 (F t)) →
        ContDiff ℝ 4 D →
        (∀ t : ℝ, ContDiffOn ℝ 2 (H t) (closure Ω)) →
        (∀ t : ℝ, HarmonicOnNhd (H t) Ω) →
        (∀ t : ℝ, EqOn (H t) (F t) (frontier Ω)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 t₀,
          ∀ x ∈ K, ∀ n : ℕ, n ≤ 4 →
            ‖iteratedFDeriv ℝ n (F t - F t₀ - (t - t₀) • D) x‖ ≤
              ε * |t - t₀|) →
        ∃ HD : E → ℝ,
          IsWeakHarmonic Ω HD ∧
          DeGiorgi.MemH01 (fun x => HD x - D x) Ω ∧
          ContDiffOn ℝ 2 HD (closure Ω) ∧
          HarmonicOnNhd HD Ω ∧
          EqOn HD D (frontier Ω) ∧
          (∀ M : ℝ, 0 ≤ M →
            (∀ x ∈ K, ∀ n : ℕ, n ≤ 4 →
              ‖iteratedFDeriv ℝ n D x‖ ≤ M) →
            ∀ x ∈ closure Ω, ∀ n : ℕ, n ≤ 2 →
              ‖iteratedFDerivWithin ℝ n HD (closure Ω) x‖ ≤ C * M) ∧
          (∀ x ∈ closure Ω, ∀ n : ℕ, n ≤ 2 →
            HasDerivAt
              (fun t : ℝ => iteratedFDerivWithin ℝ n (H t) (closure Ω) x)
              (iteratedFDerivWithin ℝ n HD (closure Ω) x) t₀) := by
  obtain ⟨K, hK, C, hC, hbound⟩ :=
    finite_C4_uniform_harmonic_lifting_bound hΩ hb hgraph
      (α := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  refine ⟨K, hK, C, hC, ?_⟩
  intro F D H t₀ hF hD hH hHharm htrace hTaylor
  obtain ⟨HD, hDw, hDtrace, hD2, hDh, hDb⟩ :=
    smooth_classical_harmonic_replacement_exists hΩ hb hgraph hD
  refine ⟨HD, hDw, hDtrace, hD2, hDh, hDb, ?_, ?_⟩
  · intro M hM hj x hx n hn
    exact (hbound D hD M hM hj HD hD2 hDh hDb n hn).1 x hx
  · intro x hx n hn
    have hUD := finite_C4_uniqueDiffOn_closure hΩ hb hgraph
    have hntop : (n : ℕ∞ω) ≤ 2 := by
      exact_mod_cast hn
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [hTaylor (ε / C) (div_pos hε hC)] with t ht
    let f : E → ℝ := F t - F t₀ - (t - t₀) • D
    let R : E → ℝ := H t - H t₀ - (t - t₀) • HD
    have hf4 : ContDiff ℝ 4 f := by
      exact ((hF t).sub (hF t₀)).sub (hD.const_smul (t - t₀))
    have hR2 : ContDiffOn ℝ 2 R (closure Ω) := by
      exact ((hH t).sub (hH t₀)).sub (hD2.const_smul (t - t₀))
    have hRh : HarmonicOnNhd R Ω := by
      exact ((hHharm t).sub (hHharm t₀)).sub hDh.const_smul
    have hRb : EqOn R f (frontier Ω) := by
      intro y hy
      change H t y - H t₀ y - (t - t₀) * HD y =
        F t y - F t₀ y - (t - t₀) * D y
      rw [htrace t hy, htrace t₀ hy, hDb hy]
    have hjet :
        ‖iteratedFDerivWithin ℝ n R (closure Ω) x‖ ≤
          C * ((ε / C) * |t - t₀|) :=
      (hbound f hf4 ((ε / C) * |t - t₀|)
        (mul_nonneg (div_pos hε hC).le (abs_nonneg _))
        ht R hR2 hRh hRb n hn).1 x hx
    have hcT := ((hH t) x hx).of_le hntop
    have hc0 := ((hH t₀) x hx).of_le hntop
    have hcD := (hD2 x hx).of_le hntop
    have hRjet :
        iteratedFDerivWithin ℝ n R (closure Ω) x =
          iteratedFDerivWithin ℝ n (H t) (closure Ω) x -
            iteratedFDerivWithin ℝ n (H t₀) (closure Ω) x -
            (t - t₀) • iteratedFDerivWithin ℝ n HD (closure Ω) x := by
      dsimp only [R]
      rw [iteratedFDerivWithin_sub_apply
        (f := H t - H t₀) (g := (t - t₀) • HD)
        (hcT.sub hc0) (hcD.const_smul (t - t₀)) hUD hx]
      rw [iteratedFDerivWithin_sub_apply
        (f := H t) (g := H t₀) hcT hc0 hUD hx]
      rw [iteratedFDerivWithin_const_smul_apply
        (f := HD) hcD hUD hx]
    rw [hRjet] at hjet
    have hscale :
        C * ((ε / C) * |t - t₀|) = ε * ‖t - t₀‖ := by
      rw [Real.norm_eq_abs]
      field_simp [hC.ne']
    simpa only [hscale] using hjet

end RadialPower.Transport
