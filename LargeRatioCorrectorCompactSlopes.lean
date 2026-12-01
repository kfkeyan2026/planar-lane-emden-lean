import LargeRatioCorrectorCompactBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

theorem regular_equation_weighted_slope_bound {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc 0 R, |f t| ≤ M) {r : ℝ} (hr : r ∈ Icc 0 R) :
    r*|dw r| ≤ R^2*M := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := r) (C := R*M) (f := fun t => t*f t) (fun t ht => ?_)
  · have he := h.flux hr.1
    change r*dw r=∫t in 0..r,t*f t at he
    rw [← he,Real.norm_eq_abs,abs_mul,abs_of_nonneg hr.1] at hh
    simp only [sub_zero,abs_of_nonneg hr.1] at hh
    have hm := mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hR hM)
    nlinarith
  · rw [uIoc_of_le hr.1] at ht
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1.le]
    exact mul_le_mul (ht.2.trans hr.2) (hf t ⟨ht.1.le,ht.2.trans hr.2⟩)
      (abs_nonneg _) hR

/-- Pointwise source control for the actual corrector, using only the
actual local values and the original profile bounds. -/
theorem actual_corrector_source_pair_bound {S K M κ s : ℝ}
    (hK : 0 ≤ K) (_hM : 0 ≤ M) (hκ : 1 ≤ κ)
    (sol : Solution s) (hs : FiniteMass sol) (r : ℝ)
    (hu : |sol.u r| ≤ K) (hv : |sol.v r| ≤ K)
    (heu : Real.exp (sol.u r) ≤ Real.exp S) (hev : Real.exp (sol.v r) ≤ 1)
    (hL : |(firstCorrector sol hs κ).X r|+|(firstCorrector sol hs κ).Y r| ≤ M) :
    let L := firstCorrector sol hs κ
    |correctorForcingX sol r-Real.exp (sol.v r)*L.Y r|+
      |correctorForcingY sol κ r-Real.exp (sol.u r)*L.X r|
      ≤ (1+Real.exp S)*(K^2+M) := by
  let L := firstCorrector sol hs κ
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hu2 : (sol.u r)^2 ≤ K^2 := by nlinarith [sq_abs (sol.u r),abs_nonneg (sol.u r)]
  have hv2 : (sol.v r)^2 ≤ K^2 := by nlinarith [sq_abs (sol.v r),abs_nonneg (sol.v r)]
  have huκ : (sol.u r)^2/(2*κ) ≤ K^2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*κ)).mpr
    nlinarith [sq_nonneg K]
  have hvκ : (sol.v r)^2/2 ≤ K^2 := by nlinarith [sq_nonneg K]
  have hfx : 0 ≤ correctorForcingX sol r := by dsimp [correctorForcingX];positivity
  have hfy : 0 ≤ correctorForcingY sol κ r := by dsimp [correctorForcingY];positivity
  have hx := abs_sub (correctorForcingX sol r) (Real.exp (sol.v r)*L.Y r)
  have hy := abs_sub (correctorForcingY sol κ r) (Real.exp (sol.u r)*L.X r)
  rw [abs_of_nonneg hfx,abs_mul,abs_of_pos (Real.exp_pos _)] at hx
  rw [abs_of_nonneg hfy,abs_mul,abs_of_pos (Real.exp_pos _)] at hy
  have hfxb : correctorForcingX sol r ≤ K^2 := by
    dsimp [correctorForcingX]
    have hh := mul_le_mul hev hvκ (by positivity) (by norm_num : (0:ℝ) ≤ 1)
    nlinarith
  have hfyb : correctorForcingY sol κ r ≤ Real.exp S*K^2 := by
    dsimp [correctorForcingY]
    have hh := mul_le_mul heu huκ (by positivity) (Real.exp_pos S).le
    simpa only [mul_div_assoc] using hh
  have hyb := mul_le_mul_of_nonneg_right hev (abs_nonneg (L.Y r))
  have hxb := mul_le_mul_of_nonneg_right heu (abs_nonneg (L.X r))
  have hextra := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1+Real.exp S by positivity)
  change |L.X r|+|L.Y r| ≤ M at hL
  dsimp only
  nlinarith [abs_nonneg (L.X r),mul_nonneg (Real.exp_pos S).le (abs_nonneg (L.Y r))]

/-- A common bound on the value and logarithmic-radius derivative of the
actual corrector on every fixed radial interval. -/
theorem actual_first_corrector_compact_first_jet_bound {S R : ℝ}
    (hS : 0 ≤ S) (hR : 0 ≤ R) :
    ∃ C:ℝ,0<C ∧ ∀s κ:ℝ,|s|≤S → 1≤κ → ∀sol:Solution s,∀hs:FiniteMass sol,
      ∀r∈Icc 0 R,
        let L:=firstCorrector sol hs κ
        |L.X r|+|L.Y r|+r*(|L.dX r|+|L.dY r|) ≤ C := by
  obtain ⟨M,hM,hbound⟩ := actual_first_corrector_compact_value_bound hS hR
  let K:=S+R^2+Real.exp S*R^2+1
  let D:=(1+Real.exp S)*(K^2+M)
  have hK : 0 ≤ K := by dsimp [K];positivity
  have hD : 0 ≤ D := by dsimp [D];positivity
  refine ⟨M+2*R^2*D+1,by positivity,?_⟩
  intro s κ hs hκ sol hmass r hr
  let L:=firstCorrector sol hmass κ
  have hsrc (t:ℝ) (ht:t∈Icc 0 R) :
      |correctorForcingX sol t-Real.exp (sol.v t)*L.Y t|+
      |correctorForcingY sol κ t-Real.exp (sol.u t)*L.X t| ≤ D := by
    obtain ⟨hu,hv,heu,hev⟩ := actual_profile_compact_bounds hS hR sol hs ht
    exact actual_corrector_source_pair_bound hK hM.le hκ sol hmass t
      (hu.trans (by dsimp [K];nlinarith [mul_nonneg (Real.exp_pos S).le (sq_nonneg R)]))
      (hv.trans (by dsimp [K];nlinarith [sq_nonneg R])) heu hev
      (hbound s κ hs hκ sol hmass t ht)
  have hx := regular_equation_weighted_slope_bound L.equation_X hR hD
    (fun t ht => (le_add_of_nonneg_right (abs_nonneg _)).trans (hsrc t ht)) hr
  have hy := regular_equation_weighted_slope_bound L.equation_Y hR hD
    (fun t ht => (le_add_of_nonneg_left (abs_nonneg _)).trans (hsrc t ht)) hr
  have hv := hbound s κ hs hκ sol hmass r hr
  change |L.X r|+|L.Y r| ≤ M at hv
  dsimp only
  nlinarith

theorem prescribed_ratio_corrector_compact_first_jet_bound {R : ℝ} (hR : 0 ≤ R) :
    ∃ C:ℝ,0<C ∧ ∀κ:ℝ,∀hκ:1≤κ,
      let sol:=globalSolution (massRatioParameter globalSolution κ)
      let hm:FiniteMass sol:=(massRatioParameter_spec globalSolution
        (lt_of_lt_of_le zero_lt_one hκ)).1
      ∀r∈Icc 0 R,
        let L:=firstCorrector sol hm κ
        |L.X r|+|L.Y r|+r*(|L.dX r|+|L.dY r|) ≤ C := by
  obtain ⟨hS,hJ⟩ := finite_mass_parameters_interval globalSolution
  obtain ⟨C,hC,hb⟩ := actual_first_corrector_compact_first_jet_bound hS.le hR
  refine ⟨C,hC,?_⟩
  intro κ hκ
  have hm := (massRatioParameter_spec globalSolution (lt_of_lt_of_le zero_lt_one hκ)).1
  have hs : |massRatioParameter globalSolution κ| ≤ shootingEndpoint globalSolution := by
    have hj : massRatioParameter globalSolution κ∈finiteMassParameters globalSolution := hm
    rw [hJ] at hj
    exact abs_le.mpr ⟨hj.1.le,hj.2.le⟩
  exact hb _ κ hs hκ _ hm

end RadialShooting.LargeRatioCorrector
