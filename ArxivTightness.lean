import KnownEntireOriginalStatement
import ReversePohozaevNoAdditionalMassOriginal

set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory Filter PlanarPDE
open RadialPower.LocalDefects RadialPower.ReversePohozaev
open scoped Topology
namespace PlanarArxiv

/-- The rescaled source is extended by zero outside its own growing core. -/
def corePower (m R : ℕ → ℝ) (Z : ℕ → Plane → ℝ) (n : ℕ) : Plane → ℝ :=
  (ball (0:Plane) (R n)).indicator (fun x => (1+Z n x/m n)^(m n))

private theorem core_mass_bounds {m R : ℕ → ℝ} {Z : ℕ → Plane → ℝ} {W : Plane → ℝ}
    {M : ℝ} (hm : Tendsto m atTop atTop) (hpos : ∀ n, 0 < m n)
    (hR : Tendsto R atTop atTop)
    (hbase : ∀ n x, x ∈ ball 0 (R n) → 0≤1+Z n x/m n)
    (hc : ∀ n, ContinuousOn (Z n) (closedBall 0 (R n)))
    (hW : Continuous W)
    (hloc : ∀ K:ℝ, TendstoUniformlyOn Z W atTop (closedBall 0 K))
    (ht : Tendsto (fun n => ∫ x, corePower m R Z n x) atTop (𝓝 M)) :
    (∫ x, Real.exp (W x)) ≤ M ∧
    ((∫ x, Real.exp (W x)) = M → ∀ ε:ℝ, 0<ε → ∃ K:ℝ, 1≤K ∧
      ∀ᶠ n in atTop, (∫ x in (closedBall (0:Plane) K)ᶜ, corePower m R Z n x)<ε) := by
  classical
  have hpow n : ContinuousOn (fun x => (1+Z n x/m n)^(m n)) (closedBall 0 (R n)) :=
    (continuousOn_const.add ((hc n).div_const _)).rpow_const (fun _ _ => Or.inr (hpos n).le)
  have hi n : Integrable (corePower m R Z n) := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    exact ((hpow n).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hmeas n : Measurable (corePower m R Z n) :=
    ((hpow n).mono ball_subset_closedBall).measurable_piecewise continuousOn_const measurableSet_ball
  have hn n x : 0 ≤ corePower m R Z n x := by
    by_cases hx : x ∈ ball (0:Plane) (R n)
    · simpa [corePower, hx] using Real.rpow_nonneg (hbase n x hx) (m n)
    · simp [corePower,hx]
  have hF := Real.continuous_exp.comp hW
  have hlocal K (_ : 0<K) := (closed_ball_uniform_integrals hmeas hF.continuousOn
    (truncated_ordinary_power_uniform hm hR hbase hW.continuousOn (hloc K))).2
  obtain ⟨hiF,hFM⟩ := integrable_of_local_and_total_mass_limits _ _ hi hn hF
    (fun x => (Real.exp_pos (W x)).le) hlocal ht
  exact ⟨hFM, fun h => ordinary_tightness_of_local_total_convergence _ _ hi hiF hlocal (h ▸ ht)⟩

/-- Lemma 5.12, formulated directly for the rescaled components. The radius R
    can be any divergent sequence (in the paper R=ρ/δ). No larger ball is used.
    The finite exponents and the local PDE limit are explicit. -/
theorem no_additional_mass {p q R : ℕ → ℝ} {u v : ℕ → Plane → ℝ} {U V : Plane → ℝ}
    {A B : ℝ} (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hposp : ∀ n, 0<p n) (hposq : ∀ n, 0<q n) (hR : Tendsto R atTop atTop)
    (hbu : ∀ n x, x ∈ ball 0 (R n) → 0≤1+u n x/q n)
    (hbv : ∀ n x, x ∈ ball 0 (R n) → 0≤1+v n x/p n)
    (hcu : ∀ n, ContinuousOn (u n) (closedBall 0 (R n)))
    (hcv : ∀ n, ContinuousOn (v n) (closedBall 0 (R n)))
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hΔU : ∀ x, -Laplacian.laplacian U x=Real.exp (V x))
    (hΔV : ∀ x, -Laplacian.laplacian V x=Real.exp (U x))
    (hiU : Integrable (fun x => Real.exp (U x))) (hiV : Integrable (fun x => Real.exp (V x)))
    (hu : ∀ K:ℝ, TendstoUniformlyOn u U atTop (closedBall 0 K))
    (hv : ∀ K:ℝ, TendstoUniformlyOn v V atTop (closedBall 0 K))
    (hA : Tendsto (fun n => ∫ x, corePower p R v n x) atTop (𝓝 (2*Real.pi*A)))
    (hB : Tendsto (fun n => ∫ x, corePower q R u n x) atTop (𝓝 (2*Real.pi*B)))
    (hAB : A*B≤2*(A+B)) :
    A=(∫ x, Real.exp (V x))/(2*Real.pi) ∧ B=(∫ x, Real.exp (U x))/(2*Real.pi) ∧
    (∀ ε:ℝ, 0<ε → ∃ K:ℝ, 1≤K ∧ ∀ᶠ n in atTop,
      (∫ x in (closedBall (0:Plane) K)ᶜ, corePower p R v n x)<ε) ∧
    (∀ ε:ℝ, 0<ε → ∃ K:ℝ, 1≤K ∧ ∀ᶠ n in atTop,
      (∫ x in (closedBall (0:Plane) K)ᶜ, corePower q R u n x)<ε) := by
  obtain ⟨_,_,_,ha,hb,hm,_⟩ :=
    KnownEntire.original_known_entire.1 U V hU hV hΔU hΔV hiU hiV
  obtain ⟨hav,hvTail⟩ := core_mass_bounds hp hposp hR hbv hcv hV.continuous hv hA
  obtain ⟨hbu',huTail⟩ := core_mass_bounds hq hposq hR hbu hcu hU.continuous hu hB
  have hc : 0 < 2*Real.pi := by positivity
  obtain ⟨heA,heB⟩ := actual_no_additional_mass_algebra ha hb hm
    ((div_le_iff₀ hc).mpr (by simpa only [mul_comm A] using hav))
    ((div_le_iff₀ hc).mpr (by simpa only [mul_comm B] using hbu')) hAB
  exact ⟨heA,heB,hvTail (by linarith only [(eq_div_iff hc.ne').mp heA]),
    huTail (by linarith only [(eq_div_iff hc.ne').mp heB])⟩
end PlanarArxiv
