import LinearNeumannSeries
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {p : ℝ≥0∞} [Fact (1≤p)]

/-- Actual compatible operator powers remain AE equal in their two spaces. -/
theorem compatible_lp_operator_powers
    (T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (hc : ∀ (f2 : Lp ℝ 2 μ) (fp : Lp ℝ p μ), (f2:X→ℝ) =ᵐ[μ] (fp:X→ℝ) → (T2 f2:X→ℝ) =ᵐ[μ] (Tp fp:X→ℝ))
    (G2 : Lp ℝ 2 μ) (Gp : Lp ℝ p μ) (hG : (G2:X→ℝ) =ᵐ[μ] (Gp:X→ℝ))
    (k : ℕ) : ((T2^k) G2:X→ℝ) =ᵐ[μ] ((Tp^k) Gp:X→ℝ) := by
  induction k with
  | zero => simpa only [pow_zero,one_apply_eq_self] using hG
  | succ k ih =>
    simpa only [pow_succ',mul_apply_eq_comp] using hc _ _ ih

/-- Both actual partial sums have the same raw function almost everywhere. -/
theorem compatible_lp_operator_partial_sums
    (T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (hc : ∀ (f2 : Lp ℝ 2 μ) (fp : Lp ℝ p μ), (f2:X→ℝ) =ᵐ[μ] (fp:X→ℝ) → (T2 f2:X→ℝ) =ᵐ[μ] (Tp fp:X→ℝ))
    (G2 : Lp ℝ 2 μ) (Gp : Lp ℝ p μ) (hG : (G2:X→ℝ) =ᵐ[μ] (Gp:X→ℝ))
    (N : ℕ) : ((∑ k ∈ Finset.range N, (T2^k) G2):Lp ℝ 2 μ) =ᵐ[μ]
      (((∑ k ∈ Finset.range N, (Tp^k) Gp):Lp ℝ p μ):X→ℝ) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 μ).trans (Lp.coeFn_zero ℝ p μ).symm
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact (Lp.coeFn_add _ _).trans
      ((ih.add (compatible_lp_operator_powers T2 Tp hc G2 Gp hG N)).trans (Lp.coeFn_add _ _).symm)

/-- Neumann bootstrap constructs the higher-Lp representative from the
 given L2 solution, without assuming that solution has higher integrability. -/
theorem compatible_neumann_Lp_bootstrap
    (T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (hT2 : ‖T2‖<1) (hTp : ‖Tp‖<1)
    (hc : ∀ (f2 : Lp ℝ 2 μ) (fp : Lp ℝ p μ), (f2:X→ℝ) =ᵐ[μ] (fp:X→ℝ) → (T2 f2:X→ℝ) =ᵐ[μ] (Tp fp:X→ℝ))
    (G2 : Lp ℝ 2 μ) (Gp : Lp ℝ p μ) (hG : (G2:X→ℝ) =ᵐ[μ] (Gp:X→ℝ))
    (F2 : Lp ℝ 2 μ) (hF : F2=G2+T2 F2) :
    ∃ Fp : Lp ℝ p μ, (F2:X→ℝ) =ᵐ[μ] (Fp:X→ℝ) ∧
      Fp=Gp+Tp Fp ∧ ‖Fp‖≤‖Gp‖/(1-‖Tp‖) ∧
      MemLp (F2:X→ℝ) p μ := by
  let Fp := neumannSeries Tp Gp
  have ht2 := tendstoInMeasure_of_tendsto_Lp (neumannSeries_partial_sums hT2 G2)
  have htp := tendstoInMeasure_of_tendsto_Lp (neumannSeries_partial_sums hTp Gp)
  have ha : ((neumannSeries T2 G2 : Lp ℝ 2 μ):X→ℝ) =ᵐ[μ] (Fp:X→ℝ) :=
    tendstoInMeasure_ae_unique ht2 (htp.congr
      (fun N => (compatible_lp_operator_partial_sums T2 Tp hc G2 Gp hG N).symm) Filter.EventuallyEq.rfl)
  have he : F2=neumannSeries T2 G2 := neumannSeries_unique hT2 hF
  rw [← he] at ha
  exact ⟨Fp,ha,neumannSeries_eq hTp Gp,neumannSeries_norm_le hTp Gp,
    (memLp_congr_ae ha).mpr (Lp.memLp Fp)⟩

/-- Uniform half-contraction form, including the actual higher seminorm
 of the original L2 representative. -/
theorem compatible_neumann_Lp_bootstrap_half
    (T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (hT2 : ‖T2‖≤1/2) (hTp : ‖Tp‖≤1/2)
    (hc : ∀ (f2 : Lp ℝ 2 μ) (fp : Lp ℝ p μ), (f2:X→ℝ) =ᵐ[μ] (fp:X→ℝ) → (T2 f2:X→ℝ) =ᵐ[μ] (Tp fp:X→ℝ))
    (G2 : Lp ℝ 2 μ) (Gp : Lp ℝ p μ) (hG : (G2:X→ℝ) =ᵐ[μ] (Gp:X→ℝ))
    (F2 : Lp ℝ 2 μ) (hF : F2=G2+T2 F2) :
    ∃ Fp : Lp ℝ p μ, (F2:X→ℝ) =ᵐ[μ] (Fp:X→ℝ) ∧
      Fp=Gp+Tp Fp ∧ ‖Fp‖≤2*‖Gp‖ ∧ MemLp (F2:X→ℝ) p μ ∧
      (eLpNorm (F2:X→ℝ) p μ).toReal≤2*‖Gp‖ := by
  obtain ⟨Fp,he,hfix,hb,hm⟩ := compatible_neumann_Lp_bootstrap T2 Tp
    (by linarith) (by linarith) hc G2 Gp hG F2 hF
  have hden : 0<1-‖Tp‖ := by linarith
  have hh := (le_div_iff₀ hden).mp hb
  have hnorm : ‖Fp‖≤2*‖Gp‖ := by
    have hn := norm_nonneg Fp
    nlinarith
  refine ⟨Fp,he,hfix,hnorm,hm,?_⟩
  rw [eLpNorm_congr_ae he,← Lp.norm_def]
  exact hnorm

end RadialPower.ProjectedLinear
