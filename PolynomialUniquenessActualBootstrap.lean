import TubeUniquenessActualEnlarged
import TubeUniquenessArchonEnlargedBall
import NonlinearActualFixedPoint

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.TubeUniqueness
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  Residual ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine projected nonlinear solution in a small polynomial ball
automatically lies in a uniform exponential ball. The inverse, residual
and quadratic estimates are all supplied from the original background. -/
theorem actual_background_polynomial_bootstrap {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1) (hcut : ∀s,3*ρ ≤ s → χ s=0) :
    ∃P r C : ℝ,0 < P ∧ 0 < r ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀W : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c : Fin N×Fin 2 → ℝ,
      ‖W‖ ≤ r/d.p^2 →
      (let F := -d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU W;
        d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
          (closedDatumExtension W.1) (closedDatumExtension W.2) c) →
      ‖W.1‖+‖W.2‖ ≤ C*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
  obtain ⟨PL,CL,hPL,hCL,hInv⟩ := actual_closed_inverse_weighted_bound
    hΩ hb hg hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1
    (by linarith : η < m-2) hχb hχ hnear hcut
  obtain ⟨PN,CN,_hPN,hCN,hNon⟩ := actual_nonlinear_remainder_bounds (C₀:=1)
    hΩ hb hg hJ hk₀ hk (by linarith) hm.le hρ hH hCg hCr (by norm_num) hK hinside
  obtain ⟨PR,CR,_hPR,hCR,hRes⟩ := uniform_actual_residual_bound
    hΩ hb hg hJ hk₀ hk (by linarith) hσ.le hη hη1 hηm hρ hH hCg hCr hK hinside hsep
  let C₃ := 4*CL*CN
  have hC₃ : 0 < C₃ := by dsimp [C₃]; positivity
  let r := min 1 (1/(2*C₃))
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrs : C₃*1*r ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right 1 (1/(2*C₃))) hC₃.le
    change C₃*r ≤ C₃*(1/(2*C₃)) at hh
    have he : C₃*(1/(2*C₃))=1/2 := by field_simp
    rw [he] at hh
    simpa only [mul_one] using hh
  refine ⟨max PL (max PN (max PR 2)),r,4*CL*CR,
    hPL.trans_le (le_max_left _ _),hr,by positivity,?_⟩
  intro d hp W c hW hsol
  have hpL : PL ≤ d.p := (le_max_left _ _).trans hp
  have hpN : PN ≤ d.p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpR : PR ≤ d.p := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hp2 : 2 ≤ d.p := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hp0 : 0 < d.p := by linarith
  obtain ⟨S,L,_hLdef,hSol⟩ := hInv d hpL
  let w := residualWeight σ (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
  let e := (Real.exp (-(d.p*concentrationRate d.κ)))^η
  have he : 0 ≤ e := Real.rpow_nonneg (Real.exp_pos _).le _
  let F := -d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU W
  obtain ⟨_hsol,_hu,_hv,_hu0,_hv0,_hsize,hLbound,_hc,huniq⟩ := hSol F
  obtain ⟨hWU,hWV,_hcc⟩ := huniq (closedDatumExtension W.1) (closedDatumExtension W.2) c hsol
  have hfixed : W=L F := closed_pair_eq_of_closed_extension_eq W (L F) hWU hWV
  have hNL : NonlinearRemainderEstimates Ω w (closedDatumExtension d.closedV)
      (closedDatumExtension d.closedU) d.p (d.κ*d.p) CN 1 :=
    d.nonlinear_closed_estimates (hNon d hpN).2.2
  have hR : pairWeightedSize w d.closedResidual ≤ CR*e/d.p := by
    rw [d.closedResidual_size]
    exact ((hRes d.p d.κ hpR d.hκ).2.2 d.hp d.hq d.ξ d.hξ d.z d.hz d.RU d.RV d.hspec d.hmatch
      (fun i x hx=>⟨d.herr i x hx,d.hrem i x hx⟩)).2.2
  have hw : ∀x∈Ω,1 ≤ w x := fun x _=>
    (residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1
  have hWr : ‖W‖ ≤ 1/(2*d.p) := hW.trans (by
    apply (div_le_div_iff₀ (sq_pos_of_pos hp0) (by positivity : 0 < 2*d.p)).mpr
    nlinarith)
  have hrad : 2*(1/(2*d.p)) ≤ 1/d.p := by
    have hh : 2*(1/(2*d.p))=1/d.p := by field_simp
    exact hh.le
  have hquadratic := closed_nonlinear_pair_quadratic hb d.hp d.hq hCN.le
    d.closedV d.closedU hNL (by positivity : 0 < 1/(2*d.p)) hrad W hWr
  have hforcing : pairWeightedSize w F ≤ CR*e/d.p+4*CN*d.p*‖W‖^2 :=
    (pairWeightedSize_neg_add hb hw d.closedResidual _).trans (add_le_add hR hquadratic)
  have hestimate : ‖W‖ ≤ (CL*CR)*e+C₃*d.p^2*‖W‖^2 := by
    calc
      ‖W‖ = ‖L F‖ := congrArg norm hfixed
      _ ≤ CL*d.p*pairWeightedSize w F := hLbound
      _ ≤ CL*d.p*(CR*e/d.p+4*CN*d.p*‖W‖^2) :=
        mul_le_mul_of_nonneg_left hforcing (mul_nonneg hCL.le hp0.le)
      _ = (CL*CR)*e+C₃*d.p^2*‖W‖^2 := by dsimp [C₃]; field_simp
  have hboot : ‖W‖ ≤ 2*(CL*CR)*e :=
    Archon.polynomial_ball_bootstrap ‖W‖ e (CL*CR) C₃ 1 r d.p
      (norm_nonneg _) he (mul_nonneg hCL.le hCR.le) hC₃.le zero_le_one hr.le hp0
      (by simpa only [one_mul] using hW) hrs hestimate
  calc
    ‖W.1‖+‖W.2‖ ≤ 2*‖W‖ := closed_pair_component_norms_le W
    _ ≤ 2*(2*(CL*CR)*e) := mul_le_mul_of_nonneg_left hboot (by norm_num)
    _ = (4*CL*CR)*e := by ring

end RadialPower.TubeUniqueness
