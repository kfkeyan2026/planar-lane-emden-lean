import IndividualPeaksEntireFlux
import IndividualPeaksActualEntireC2

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology
namespace RadialPower.IndividualPeaks
open LinearInverse NonlinearFixedPoint ProjectionCell Residual Geometric Matching MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem normalized_physical_radial_derivative {F : Plane→ℝ} (ξ y : Plane)
    (δ q A : ℝ) (hF : DifferentiableAt ℝ F (ξ+δ•y)) :
    fderiv ℝ (fun z : Plane=>q*(F (ξ+δ•z)/A-1)) y y =
      (q/A)*fderiv ℝ F (ξ+δ•y) (δ•y) := by
  have hm : HasFDerivAt (fun z : Plane=>ξ+δ•z)
      (δ • ContinuousLinearMap.id ℝ Plane) y :=
    ((hasFDerivAt_id y).const_smul δ).const_add ξ
  have hfcomp : HasFDerivAt (fun z : Plane=>F (ξ+δ•z))
      ((fderiv ℝ F (ξ+δ•y)).comp (δ • ContinuousLinearMap.id ℝ Plane)) y :=
    hF.hasFDerivAt.comp y hm
  have hd := (((hfcomp.mul_const A⁻¹).sub_const 1).const_mul q)
  simp only [←div_eq_mul_inv] at hd
  rw [hd.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
  ring

/-- On any fixed rescaled annulus separated from the origin, both literal
corrected components have a strictly negative physical radial derivative.
The canonical entire flux and actual C2 rate provide this internally. -/
theorem actual_corrected_middle_annulus {N : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr σ η Ccorr r₀ R : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N→Plane)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s|≤1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone : ∀s,0 ≤ s → s ≤ ρ → χ s=1) (hcut : ∀s,3*ρ ≤ s → χ s=0)
    (hCcorr : 0 < Ccorr) (hr₀ : 0 < r₀) (hR : 0 < R) :
    ∃P : ℝ,0 < P ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → ∀a : ActualNonlinearCorrection d χ η Ccorr,∀i y,
      r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      fderiv ℝ (fun x=>d.sumU x+a.φ x) (d.ξ i+δ•y) (δ•y) < 0 ∧
      fderiv ℝ (fun x=>d.sumV x+a.ψ x) (d.ξ i+δ•y) (δ•y) < 0 := by
  obtain ⟨c,hc,hflux⟩ := entire_plane_radial_bound l u r₀ hr₀
  obtain ⟨P₀,C,hP₀,hC,herror⟩ := actual_total_entire_profile_inner_C2_rate
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hCcorr hR
  refine ⟨P₀+1+2*C*R/c,by positivity,?_⟩
  intro d hp a i y hyr hyR δ
  have hp0 : 0 < d.p := zero_lt_one.trans d.hp
  have hpP : P₀ ≤ d.p := by linarith [show 0 < 2*C*R/c by positivity]
  have hsmall : C/d.p*R ≤ c/2 := by
    have hh : 2*C*R/c ≤ d.p := by linarith
    have hh' := (div_le_iff₀ hc).mp hh
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp0).mpr
    nlinarith only [hh']
  let s := massRatioParameter globalSolution d.κ
  let sol := globalSolution s
  let A := amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)
  let B := amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)
  let U := fun z : Plane=>(d.κ*d.p)*((d.sumU (d.ξ i+δ•z)+a.φ (d.ξ i+δ•z))/A-1)
  let V := fun z : Plane=>d.p*((d.sumV (d.ξ i+δ•z)+a.ψ (d.ξ i+δ•z))/B-1)
  let eU := fun z : Plane=>U z-sol.u ‖z‖
  let eV := fun z : Plane=>V z-sol.v ‖z‖
  have he := herror d hpP a i
  change MapsTo (fun z : Plane=>d.ξ i+δ•z) (ball 0 (2*R)) Ω ∧
    ContDiffOn ℝ 2 eU (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 eV (ball 0 (2*R)) ∧
    ∀z∈closedBall (0:Plane) R,∀n:ℕ,n≤2→
      ‖iteratedFDeriv ℝ n eU z‖+‖iteratedFDeriv ℝ n eV z‖≤C/d.p at he
  have hy : y∈closedBall (0:Plane) R := by simpa only [mem_closedBall,dist_zero_right] using hyR
  have hy2 : y∈ball (0:Plane) (2*R) := closedBall_subset_ball (by linarith) hy
  have hEu := (he.2.1.contDiffAt (isOpen_ball.mem_nhds hy2)).differentiableAt (by norm_num)
  have hEv := (he.2.2.1.contDiffAt (isOpen_ball.mem_nhds hy2)).differentiableAt (by norm_num)
  have hdu := radial_hasFDerivAt sol.equation_u.derivative sol.initial_du y
  have hdv := radial_hasFDerivAt sol.equation_v.derivative sol.initial_dv y
  have hUeq : U=(fun z=>eU z+sol.u ‖z‖) := by funext z; dsimp [eU]; ring
  have hVeq : V=(fun z=>eV z+sol.v ‖z‖) := by funext z; dsimp [eV]; ring
  have herr := he.2.2.2 y hy 1 (by norm_num)
  simp only [norm_iteratedFDeriv_one] at herr
  have hs : s∈Icc l u := ⟨(hJ.contains d.κ d.hκ).1.le,(hJ.contains d.κ d.hκ).2.le⟩
  have hf := hflux s hs y hyr
  have heUbound : fderiv ℝ eU y y ≤ c/2 := by
    calc
      _ ≤ ‖fderiv ℝ eU y‖*‖y‖ := (le_abs_self _).trans ((fderiv ℝ eU y).le_opNorm y)
      _ ≤ (C/d.p)*R := mul_le_mul
        ((le_add_of_nonneg_right (norm_nonneg _)).trans herr) hyR (norm_nonneg _) (by positivity)
      _ ≤ _ := hsmall
  have heVbound : fderiv ℝ eV y y ≤ c/2 := by
    calc
      _ ≤ ‖fderiv ℝ eV y‖*‖y‖ := (le_abs_self _).trans ((fderiv ℝ eV y).le_opNorm y)
      _ ≤ (C/d.p)*R := mul_le_mul
        ((le_add_of_nonneg_left (norm_nonneg _)).trans herr) hyR (norm_nonneg _) (by positivity)
      _ ≤ _ := hsmall
  have hnegU : fderiv ℝ U y y < 0 := by
    rw [hUeq,fderiv_fun_add hEu hdu.differentiableAt,add_apply]
    change fderiv ℝ eU y y+fderiv ℝ (fun z : Plane=>(globalSolution s).u ‖z‖) y y < 0
    linarith [hf.1]
  have hnegV : fderiv ℝ V y y < 0 := by
    rw [hVeq,fderiv_fun_add hEv hdv.differentiableAt,add_apply]
    change fderiv ℝ eV y y+fderiv ℝ (fun z : Plane=>(globalSolution s).v ‖z‖) y y < 0
    linarith [hf.2]
  have hx : d.ξ i+δ•y∈Ω := he.1 hy2
  have hUdiff := (a.correctedU_C1.contDiffAt
    (mem_of_superset (hΩ.mem_nhds hx) subset_closure)).differentiableAt (by norm_num)
  have hVdiff := (a.correctedV_C1.contDiffAt
    (mem_of_superset (hΩ.mem_nhds hx) subset_closure)).differentiableAt (by norm_num)
  have hu := normalized_physical_radial_derivative (d.ξ i) y δ (d.κ*d.p) A hUdiff
  have hv := normalized_physical_radial_derivative (d.ξ i) y δ d.p B hVdiff
  change fderiv ℝ U y y=_ at hu
  change fderiv ℝ V y y=_ at hv
  rw [hu] at hnegU
  rw [hv] at hnegV
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  constructor
  · by_contra hn
    have hh := mul_nonneg (div_pos (zero_lt_one.trans d.hq) hA).le (le_of_not_gt hn)
    linarith
  · by_contra hn
    have hh := mul_nonneg (div_pos hp0 hB).le (le_of_not_gt hn)
    linarith

end RadialPower.IndividualPeaks
