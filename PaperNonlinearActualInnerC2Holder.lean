import NonlinearCenteredInteriorHolder
import PaperNonlinearCorrectionSourceClassical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual rescaled correction has small genuine C2,alpha norm on every
fixed closed inner ball. The entire source W22 estimate and all lower solution
bounds are derived from the original same-background nonlinear solution. -/
theorem actual_nonlinear_inner_C2_holder {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc R α:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀ s,0 ≤ s → s ≤ ρ → χ s=1) (hcut:∀ s,3*ρ ≤ s → χ s=0) (hM:0 < M) (hCc:0 ≤ Cc) (hR:0 < R) (hα:0 < α) (hα1:α < 1) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →
      ∀i,
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      let v:=fun y:E=>closedDatumExtension z.1 (d.ξ i+δ•y)
      let w:=fun y:E=>closedDatumExtension z.2 (d.ξ i+δ•y)
      ActualC2HolderBound α (closedBall 0 R) v (C*a) ∧
      ActualC2HolderBound α (closedBall 0 R) w (C*a) := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨P₁,C₁,hP₁,hC₁,hOne⟩ := actual_nonlinear_inner_C1_holder
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ1 hnear hM hCc
    (R:=384*R) (α:=1/2) (by positivity) (by norm_num) (by norm_num)
  obtain ⟨P₂,D,hP₂,hD,hLap⟩ := actual_nonlinear_laplacian_small
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ1 hnear hM hCc
  obtain ⟨P₃,C₃,hP₃,hC₃,hSource⟩ := actual_nonlinear_inner_source_w22
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ1 hnear hone hcut hM hCc (R:=384*R) (by positivity)
  let q : ℝ := 2/(1-α)
  have hq : 2<q := by dsimp [q]; rw [lt_div_iff₀ (by linarith : 0<1-α)]; nlinarith
  have hαq : 1-2/q=α := by dsimp [q]; field_simp; ring
  obtain ⟨B,hB,hInterior⟩ := centered_interior_holder_of_source_w22 hR hq
  let W := Real.exp (2*H)+N*Real.exp (4*H)
  have hW : 0<W := by dsimp [W]; positivity
  refine ⟨P₁+P₂+P₃+3+3/k₀,B*(C₁+D*W+C₃),by positivity,by positivity,?_⟩
  intro d hd z c a F hs hz hc i δ v w
  have hp2 : 2<d.p := by have := div_pos (by norm_num : (0:ℝ)<3) hk₀; linarith
  have hq2 : 2<d.κ*d.p := by
    have hp : 0<d.p := by linarith
    have hh : 3/k₀<d.p := by linarith
    have hh' : 3<d.p*k₀ := (div_lt_iff₀ hk₀).mp hh
    have hc' := mul_le_mul_of_nonneg_right d.hκ.1 hp.le
    nlinarith only [hh',hc']
  have hdiv : 0<3/k₀ := div_pos (by norm_num) hk₀
  obtain ⟨hmap,hc1,_⟩ := hOne d (by linarith) z c hs hz hc i
  obtain ⟨hu,hv,hlap⟩ := hLap d (by linarith) z c hs hz hc
  obtain ⟨hSWU,hSWV⟩ := hSource d (by linarith) z c hs hz hc i
  have ha : 0<a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hδ : 0<δ := Real.exp_pos _
  have hmap' : MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (384*R)) Ω :=
    fun y hy => hmap (ball_subset_ball (by linarith : 384*R≤8*(384*R)) hy)
  have hv2 : ContDiffOn ℝ 2 v (ball 0 (384*R)) := hu.comp (by fun_prop) hmap'
  have hw2 : ContDiffOn ℝ 2 w (ball 0 (384*R)) := hv.comp (by fun_prop) hmap'
  have hzsum : ‖z.1‖+‖z.2‖≤2*M*a := by linarith [norm_fst_le z,norm_snd_le z]
  have hzs : ‖z.1‖+‖z.2‖≤ max (2*M) Cc*a :=
    hzsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le)
  have hcs : (∑j,|c j|)≤ max (2*M) Cc*a/d.p :=
    hc.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le) (by linarith))
  let corr := closedSolutionCorrection d hχ.continuous z c hs hzs hcs
  obtain ⟨hSUC,hSVC,hEq⟩ := actual_nonlinear_correction_source_C2 hχ hnear hp2 hq2 corr
  let SU := fun x:E=>-d.residualU x+
    ((max (d.sumV x+closedDatumExtension z.2 x) 0)^d.p-(max (d.sumV x) 0)^d.p)+∑j,c j*d.testingWeight χ j x
  let SV := fun x:E=>-d.residualV x+
    ((max (d.sumU x+closedDatumExtension z.1 x) 0)^(d.κ*d.p)-(max (d.sumU x) 0)^(d.κ*d.p))+∑j,c j*d.testingWeight χ j x
  change ContDiffOn ℝ 2 SU Ω at hSUC
  change ContDiffOn ℝ 2 SV Ω at hSVC
  let f:=fun y:E=>δ^2*SU (d.ξ i+δ•y)
  let g:=fun y:E=>δ^2*SV (d.ξ i+δ•y)
  have hfC : ContDiffOn ℝ 2 f (ball 0 (384*R)) :=
    contDiffOn_const.mul (hSUC.comp (by fun_prop) hmap')
  have hgC : ContDiffOn ℝ 2 g (ball 0 (384*R)) :=
    contDiffOn_const.mul (hSVC.comp (by fun_prop) hmap')
  have hfW : HasActualW22Bound f (ball 0 (384*R)) (C₃*a) := by
    apply hSWU.congr isOpen_ball
    intro y _
    dsimp [f,SU,w]
    ring
  have hgW : HasActualW22Bound g (ball 0 (384*R)) (C₃*a) := by
    apply hSWV.congr isOpen_ball
    intro y _
    dsimp [g,SV,v]
    ring
  have heU (y:E) (hy:y∈ball 0 (384*R)) : -Laplacian.laplacian v y=f y := by
    change -Laplacian.laplacian (fun x=>closedDatumExtension z.1 (d.ξ i+δ•x)) y=_
    rw [laplacian_translate_rescale _ _ hδ.ne',←mul_neg]
    exact congrArg (fun t:ℝ=>δ^2*t) (hEq _ (hmap' hy)).1
  have heV (y:E) (hy:y∈ball 0 (384*R)) : -Laplacian.laplacian w y=g y := by
    change -Laplacian.laplacian (fun x=>closedDatumExtension z.2 (d.ξ i+δ•x)) y=_
    rw [laplacian_translate_rescale _ _ hδ.ne',←mul_neg]
    exact congrArg (fun t:ℝ=>δ^2*t) (hEq _ (hmap' hy)).2
  have hwgt (y:E) : δ^2*residualWeight σ
      (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ y≤W :=
    actual_rescaled_weight_bound (by linarith [d.hp]) (hk₀.trans_le d.hκ.1)
      (by linarith) (fun j=>(d.z j).1) (fun j=>(d.hz j).1) d.ξ i y
  have hpairLap (y:E) (hy:y∈ball 0 (384*R)) :
      |Laplacian.laplacian v y|+|Laplacian.laplacian w y|≤D*W*a := by
    change |Laplacian.laplacian (fun x=>closedDatumExtension z.1 (d.ξ i+δ•x)) y|+
      |Laplacian.laplacian (fun x=>closedDatumExtension z.2 (d.ξ i+δ•x)) y|≤_
    rw [laplacian_translate_rescale _ _ hδ.ne',laplacian_translate_rescale _ _ hδ.ne',
      abs_mul,abs_mul,abs_of_nonneg (sq_nonneg δ)]
    have hh := mul_le_mul_of_nonneg_left (hlap _ (hmap' hy)) (sq_nonneg δ)
    have hh' := mul_le_mul_of_nonneg_left (hwgt (d.ξ i+δ•y)) (mul_nonneg hD.le ha.le)
    nlinarith only [hh,hh']
  have hsmall (y:E) (hy:y∈ball 0 (384*R)) :
      (|v y|≤(C₁+D*W)*a ∧ ‖fderiv ℝ v y‖≤(C₁+D*W)*a ∧
        |Laplacian.laplacian v y|≤(C₁+D*W)*a) ∧
      (|w y|≤(C₁+D*W)*a ∧ ‖fderiv ℝ w y‖≤(C₁+D*W)*a ∧
        |Laplacian.laplacian w y|≤(C₁+D*W)*a) := by
    have hh := hc1 y (ball_subset_closedBall hy)
    change |v y|+‖fderiv ℝ v y‖+(|w y|+‖fderiv ℝ w y‖)≤C₁*a at hh
    have hl := hpairLap y hy
    have hx := mul_nonneg (mul_nonneg hD.le hW.le) ha.le
    have hx' := mul_nonneg hC₁.le ha.le
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
    all_goals nlinarith only [hh,hl,hx,hx',abs_nonneg (v y),abs_nonneg (w y),
      norm_nonneg (fderiv ℝ v y),norm_nonneg (fderiv ℝ w y),
      abs_nonneg (Laplacian.laplacian v y),abs_nonneg (Laplacian.laplacian w y)]
  have h1 := hInterior v f ((C₁+D*W)*a) (C₃*a) hv2 hfC (by positivity)
    (fun y hy=>(hsmall y hy).1) hfW heU
  have h2 := hInterior w g ((C₁+D*W)*a) (C₃*a) hw2 hgC (by positivity)
    (fun y hy=>(hsmall y hy).2) hgW heV
  constructor
  · convert h1 using 1
    · exact hαq.symm
    · ring
  · convert h2 using 1
    · exact hαq.symm
    · ring

end PlanarArxiv.Construction
