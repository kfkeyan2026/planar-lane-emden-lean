import LargeRatioCorrectorLogarithmic
import RadialShootingPlanar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- Initial values in a bounded interval give genuine uniform profile bounds
on a fixed radial interval, without any endpoint tail estimate. -/
theorem actual_profile_compact_bounds {S R : ℝ} (hS : 0≤S) (hR : 0≤R)
    {s : ℝ} (sol : Solution s) (hs : |s|≤S) {r : ℝ} (hr : r∈Icc 0 R) :
    |sol.u r|≤S+R^2 ∧ |sol.v r|≤Real.exp S*R^2 ∧
    Real.exp (sol.u r)≤Real.exp S ∧ Real.exp (sol.v r)≤1 := by
  have hc := sol.decrease_and_tendsto.2.2.1
  have hu := sol.equation_u.sub_center_quadratic (M:=1) (fun t ht => by
    rw [abs_neg,abs_of_pos (Real.exp_pos _)]
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (hc t ht).2) hr.1
  have hv := sol.equation_v.sub_center_quadratic (M:=Real.exp S) (fun t ht => by
    rw [abs_neg,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((hc t ht).1.trans ((le_abs_self s).trans hs))) hr.1
  rw [sol.initial_u,one_mul] at hu
  rw [sol.initial_v,sub_zero] at hv
  have hr2 : r^2≤R^2 := by nlinarith [hr.1,hr.2]
  refine ⟨?_,hv.trans (mul_le_mul_of_nonneg_left hr2 (Real.exp_pos S).le),
    Real.exp_le_exp.mpr ((hc r hr.1).1.trans ((le_abs_self s).trans hs)),?_⟩
  · have ha := abs_add_le (sol.u r-s) s
    have : 0≤S+R^2 := by positivity
    rw [sub_add_cancel] at ha
    linarith
  · simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (hc r hr.1).2

/-- A real Gronwall estimate for the already constructed first corrector;
the common constant precedes shape, ratio, solution and radial point. -/
theorem actual_first_corrector_compact_value_bound {S R : ℝ}
    (hS : 0≤S) (hR : 0≤R) :
    ∃C:ℝ,0<C ∧ ∀s κ:ℝ,|s|≤S → 1≤κ → ∀sol:Solution s,∀hs:FiniteMass sol,
      ∀r∈Icc 0 R,
        |(firstCorrector sol hs κ).X r|+|(firstCorrector sol hs κ).Y r|≤C := by
  let K:=S+R^2+Real.exp S*R^2+1
  let B:=1+Real.exp S
  let H:=B*K^2
  have hK : 0<K := by dsimp [K];positivity
  have hB : 0<B := by dsimp [B];positivity
  have hH : 0≤H := by dsimp [H];positivity
  refine ⟨R^2*H*Real.exp (B*R^2)+1,by positivity,?_⟩
  intro s κ hs hκ sol hmass r hr
  let L:=firstCorrector sol hmass κ
  have hsource (t:ℝ) (ht:t∈Icc 0 R) :
      |correctorForcingX sol t-Real.exp (sol.v t)*L.Y t|+
      |correctorForcingY sol κ t-Real.exp (sol.u t)*L.X t|≤
        B*(|L.X t|+|L.Y t|)+H := by
    obtain ⟨hu,hv,heu,hev⟩ := actual_profile_compact_bounds hS hR sol hs ht
    have huK : |sol.u t|≤K := hu.trans (by
      dsimp [K];nlinarith [mul_nonneg (Real.exp_pos S).le (sq_nonneg R)])
    have hvK : |sol.v t|≤K := hv.trans (by dsimp [K];nlinarith [sq_nonneg R])
    have hu2 : (sol.u t)^2≤K^2 := by nlinarith [sq_abs (sol.u t),abs_nonneg (sol.u t)]
    have hv2 : (sol.v t)^2≤K^2 := by nlinarith [sq_abs (sol.v t),abs_nonneg (sol.v t)]
    have hκ0 : 0<κ := lt_of_lt_of_le zero_lt_one hκ
    have huκ : (sol.u t)^2/(2*κ)≤K^2 := by
      apply (div_le_iff₀ (by positivity : 0<2*κ)).mpr
      nlinarith [sq_nonneg K]
    have hvκ : (sol.v t)^2/2≤K^2 := by nlinarith [sq_nonneg K]
    have hax := abs_sub (correctorForcingX sol t) (Real.exp (sol.v t)*L.Y t)
    have hay := abs_sub (correctorForcingY sol κ t) (Real.exp (sol.u t)*L.X t)
    have hfx : 0≤correctorForcingX sol t := by dsimp [correctorForcingX];positivity
    have hfy : 0≤correctorForcingY sol κ t := by dsimp [correctorForcingY];positivity
    rw [abs_of_nonneg hfx,abs_mul,abs_of_pos (Real.exp_pos _)] at hax
    rw [abs_of_nonneg hfy,abs_mul,abs_of_pos (Real.exp_pos _)] at hay
    have hfxb : correctorForcingX sol t≤K^2 := by
      dsimp [correctorForcingX]
      calc
        Real.exp (sol.v t)*(sol.v t)^2/2=Real.exp (sol.v t)*((sol.v t)^2/2) := by ring
        _ ≤ 1*K^2 := mul_le_mul hev hvκ (by positivity) (by norm_num)
        _ = K^2 := one_mul _
    have hfyb : correctorForcingY sol κ t≤Real.exp S*K^2 := by
      dsimp [correctorForcingY]
      calc
        Real.exp (sol.u t)*(sol.u t)^2/(2*κ)=Real.exp (sol.u t)*((sol.u t)^2/(2*κ)) := by ring
        _ ≤ Real.exp S*K^2 := mul_le_mul heu huκ (by positivity) (Real.exp_pos S).le
    have hyb := mul_le_mul_of_nonneg_right hev (abs_nonneg (L.Y t))
    have hxb := mul_le_mul_of_nonneg_right heu (abs_nonneg (L.X t))
    dsimp [B,H]
    nlinarith [abs_nonneg (L.X t),mul_nonneg (Real.exp_pos S).le (abs_nonneg (L.Y t))]
  have hh := pair_forcing_bound L.equation_X L.equation_Y hB.le hH hr.1
    (fun t ht => hsource t ⟨ht.1,ht.2.trans hr.2⟩)
  rw [L.initial_X,L.initial_Y,abs_zero,zero_add,zero_add] at hh
  have hr2 : r^2≤R^2 := by nlinarith [hr.1,hr.2]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr2 hB.le)
  have hm := mul_le_mul (mul_le_mul_of_nonneg_right hr2 hH) he
    (Real.exp_pos (B*r^2)).le (mul_nonneg (sq_nonneg R) hH)
  exact hh.trans (hm.trans (le_add_of_nonneg_right zero_le_one))

/-- The actual prescribed-ratio family has a common compact-radius bound
for every ratio at least one. Bounded shape is supplied by the previously
constructed finite-mass shooting interval. -/
theorem prescribed_ratio_corrector_compact_value_bound {R : ℝ} (hR : 0≤R) :
    ∃C:ℝ,0<C ∧ ∀κ:ℝ,∀hκ:1≤κ,
      let sol:=globalSolution (massRatioParameter globalSolution κ)
      let hm:FiniteMass sol:=(massRatioParameter_spec globalSolution
        (lt_of_lt_of_le zero_lt_one hκ)).1
      ∀r∈Icc 0 R,|(firstCorrector sol hm κ).X r|+|(firstCorrector sol hm κ).Y r|≤C := by
  obtain ⟨hS,hJ⟩ := finite_mass_parameters_interval globalSolution
  obtain ⟨C,hC,hb⟩ := actual_first_corrector_compact_value_bound hS.le hR
  refine ⟨C,hC,?_⟩
  intro κ hκ
  have hm := (massRatioParameter_spec globalSolution (lt_of_lt_of_le zero_lt_one hκ)).1
  have hs : |massRatioParameter globalSolution κ| ≤ shootingEndpoint globalSolution := by
    have hj : massRatioParameter globalSolution κ∈finiteMassParameters globalSolution := hm
    rw [hJ] at hj
    exact abs_le.mpr ⟨hj.1.le,hj.2.le⟩
  exact hb _ κ hs hκ _ hm

end RadialShooting.LargeRatioCorrector
