import ArxivTightness
import ReversePohozaevOriginalStatement

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open RadialPower.LocalDefects RadialPower.ProjectedLinear
open RadialPower.ReversePohozaev RadialPower.ReducedEquations
open scoped Topology
namespace PlanarArxiv

/-- The auxiliary radius in the existing physical Pohozaev calculation can be
    chosen as R/3 using only inclusion of the open ball of radius R. -/
def interiorCore {D : Domain} (p q δ A B : ℕ → ℝ) (ξ : ℕ → Plane) {R : ℝ}
    (hp : ∀ n, 0<p n) (hq : ∀ n, 0<q n) (hd : ∀ n, 0<δ n)
    (hA : ∀ n, 0<A n) (hB : ∀ n, 0<B n) (hR : 0<R)
    (S : ∀ n, Solution D (p n) (q n)) (hball : ∀ n, ball (ξ n) R ⊆ D.region)
    (h₁ : ∀ n, (δ n)^2*q n*(B n)^(p n)/A n=1)
    (h₂ : ∀ n, (δ n)^2*p n*(A n)^(q n)/B n=1)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop) (hdt : Tendsto δ atTop (𝓝 0)) :
    PositiveLocalSequence D where
  p := p; q := q; δ := δ; A := A; B := B; ξ := ξ; ρ := R/3
  p_pos := hp; q_pos := hq; δ_pos := hd; A_pos := hA; B_pos := hB; ρ_pos := by positivity
  solution := S
  interior n := (closedBall_subset_ball (by linarith : 2*(R/3)<R)).trans (hball n)
  balance_u := h₁; balance_v := h₂; p_tendsto := hpt; q_tendsto := hqt; δ_tendsto := hdt

/-- Proposition 5.13. The small radius s.ρ is available by interiorCore. The two
    tail bounds refer to the entire original ball of radius R. -/
theorem outer_mass_criterion {D : Domain} (s : PositiveLocalSequence D)
    {R a b : ℝ} (hsmall : s.ρ≤R) (hball : ∀ n, ball (s.ξ n) R ⊆ D.region)
    {U V : Plane → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hΔU : ∀ x, -Laplacian.laplacian U x=Real.exp (V x))
    (hΔV : ∀ x, -Laplacian.laplacian V x=Real.exp (U x))
    (hiU : Integrable (fun x => Real.exp (U x))) (hiV : Integrable (fun x => Real.exp (V x)))
    (hu : ∀ K:ℝ, TendstoUniformlyOn s.U U atTop (closedBall 0 K))
    (hv : ∀ K:ℝ, TendstoUniformlyOn s.V V atTop (closedBall 0 K))
    (e : ℕ → ℝ) (he : ∀ n, 0≤e n) (helim : Tendsto e atTop (𝓝 0))
    (hupper : ∀ᶠ n in atTop, ∀ x ∈ ball (s.ξ n) R,
      (s.solution n).u x / s.A n ≤ 1+e n ∧ (s.solution n).v x / s.B n ≤ 1+e n)
    (hμ : ∀ r ∈ Ioc 0 R, Tendsto (fun n => (s.q n/s.A n)*
      (∫ x in ball (s.ξ n) r, ((s.solution n).v x)^(s.p n))) atTop (𝓝 (2*Real.pi*a)))
    (hν : ∀ r ∈ Ioc 0 R, Tendsto (fun n => (s.p n/s.B n)*
      (∫ x in ball (s.ξ n) r, ((s.solution n).u x)^(s.q n))) atTop (𝓝 (2*Real.pi*b)))
    (H J : Plane → ℝ) (hreg : ∃ η:ℝ, 0<η ∧
      ContDiffOn ℝ 1 H (ball 0 η) ∧ ContDiffOn ℝ 1 J (ball 0 η))
    (hgradU : ∀ r ∈ Ioo 0 R, ∀ ε>0, ∀ᶠ n in atTop, ∀ x:Plane, r/2≤‖x‖ → ‖x‖≤r →
      ‖DeGiorgi.smoothGradField (fun y => s.q n/s.A n*(s.solution n).u y) (s.ξ n+x) -
        DeGiorgi.smoothGradField (logPolePotential 0 (2*Real.pi*a) H) x‖<ε)
    (hgradV : ∀ r ∈ Ioo 0 R, ∀ ε>0, ∀ᶠ n in atTop, ∀ x:Plane, r/2≤‖x‖ → ‖x‖≤r →
      ‖DeGiorgi.smoothGradField (fun y => s.p n/s.B n*(s.solution n).v y) (s.ξ n+x) -
        DeGiorgi.smoothGradField (logPolePotential 0 (2*Real.pi*b) J) x‖<ε) :
    a*b≤2*(a+b) ∧
    (∀ ε:ℝ, 0<ε → ∃ K:ℝ, 1≤K ∧ ∀ᶠ n in atTop,
      (∫ x in (closedBall (0:Plane) K)ᶜ, corePower s.p (fun j => R/s.δ j) s.V n x)<ε) ∧
    (∀ ε:ℝ, 0<ε → ∃ K:ℝ, 1≤K ∧ ∀ᶠ n in atTop,
      (∫ x in (closedBall (0:Plane) K)ᶜ, corePower s.q (fun j => R/s.δ j) s.U n x)<ε) := by
  have hR := s.ρ_pos.trans_le hsmall
  have hineq := actual_sequence_outer_mass_inequality s e he helim
    (hupper.mono fun n hn x hx => hn x (ball_subset_ball hsmall hx))
    (fun r hr => hμ r ⟨hr.1, hr.2.trans hsmall⟩) (fun r hr => hν r ⟨hr.1,hr.2.trans hsmall⟩)
    H J hreg (fun r hr => hgradU r ⟨hr.1, hr.2.trans_le hsmall⟩)
    (fun r hr => hgradV r ⟨hr.1,hr.2.trans_le hsmall⟩)
  have hmap n : MapsTo (fun y : Plane => s.ξ n+s.δ n • y)
      (ball 0 (R/s.δ n)) D.region := fun y hy =>
    hball n ((affine_core_mem_iff (s.δ_pos n) _ y R).mpr hy)
  have hcl n : MapsTo (fun y : Plane => s.ξ n+s.δ n • y)
      (closedBall 0 (R/s.δ n)) (closure D.region) := by
    have hc := (hmap n).closure_of_continuousOn (by fun_prop)
    rwa [closure_ball _ (div_pos hR (s.δ_pos n)).ne'] at hc
  have hbase (m B v : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hB : ∀ n, 0<B n)
      (n:ℕ) (hx : 0≤v n) : 0≤1+m n*(v n/B n-1)/m n := by
    rw [mul_div_cancel_left₀ _ (hm n).ne']
    linarith [div_nonneg hx (hB n).le]
  have hrdiv := (shrinking_scale_log_and_radius s.δ_pos s.δ_tendsto hR).2.1
  have hbig := no_additional_mass s.p_tendsto s.q_tendsto s.p_pos s.q_pos hrdiv
    (fun n x hx => hbase s.q s.A (fun i => (s.solution i).u (s.ξ i+s.δ i • x)) s.q_pos
      s.A_pos n ((s.solution n).positive_u _ (hmap n hx)).le)
    (fun n x hx => hbase s.p s.B (fun i => (s.solution i).v (s.ξ i+s.δ i • x)) s.p_pos
      s.B_pos n ((s.solution n).positive_v _ (hmap n hx)).le)
    (u:=s.U) (v:=s.V)
    (fun n => continuousOn_const.mul ((((s.solution n).continuous_u.comp
      (by fun_prop) (hcl n)).div_const _).sub continuousOn_const))
    (fun n => continuousOn_const.mul ((((s.solution n).continuous_v.comp
      (by fun_prop) (hcl n)).div_const _).sub continuousOn_const))
    hU hV hΔU hΔV hiU hiV hu hv
    ((hμ R ⟨hR,le_rfl⟩).congr (fun n => by
      rw [corePower,integral_indicator measurableSet_ball]
      exact (normalized_power_integral (s.p_pos n) (s.δ_pos n) (s.A_pos n) (s.B_pos n)
        (s.balance_u n) _ _ (fun x hx => ((s.solution n).positive_v x (hball n hx)).le)).symm))
    ((hν R ⟨hR,le_rfl⟩).congr (fun n => by
      rw [corePower,integral_indicator measurableSet_ball]
      exact (normalized_power_integral (s.q_pos n) (s.δ_pos n) (s.B_pos n) (s.A_pos n)
        (s.balance_v n) _ _ (fun x hx => ((s.solution n).positive_u x (hball n hx)).le)).symm))
    hineq
  exact ⟨hineq,hbig.2.2⟩
end PlanarArxiv
