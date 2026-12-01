import PaperMorseScaledCorrectionGradient
import PaperTubeModulationGlobalGradient
import PaperCorrectionClosedPair
import PaperConstructedNondegenerateMomentBound
import PaperReducedActualProjectionGramDecay
import PaperReducedActualCorrectionGramDecay

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology NNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open BoundaryGeometry.HolderGeometry PlanarPDE.NormalizedBoundary RadialPower
open RadialPower.LinearInverse RadialPower.Residual RadialPower.ProjectedLinear
open RadialPower.ProjectionCell RadialPower.Matching RadialPower.Geometric RadialPower.NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

open RadialPower.ReducedEquations RadialPower.Residual.Spatial

theorem actual_localized_total_gradient_bound {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x) (hα:0<α) (hα₁:α<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2+σ < m)
    (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ₂:σ≤2) (hη:0<η) (hη₁:η<1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hM:0<M) {ζ:ℝ→ℝ} (hζb:∀r≥0,|ζ r|≤1) (hcut:∀r,7*ρ/2≤r→ζ r=0):
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀d:ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p→
      ∀a:ActualNonlinearCorrection d χ η M,∀i k x,x∈Ω→
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      d.p*δ*|ζ ‖x-d.ξ i‖*coordinatePartial (fun y=>(d.sumU y+a.φ y)+(d.sumV y+a.ψ y)) k x|≤C:=by
  obtain ⟨PC,Cc,hPC,hCc,hcorr⟩:=actual_correction_gradient_on_scaled_disks ho hb hg hholder hα hα₁
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ₂ hη hη₁ hηm hχb hχ hnear hM hM.le
  obtain ⟨PB,Cb,_,hCb,hback⟩:=actual_background_global_scaled_gradient ho hb hg hholder hα hα₁
    hJ hk₀ hk (by linarith) hρ hH hCg hCr hK hinside hsep
  let lam:=k₀/(2*(1+k₁))
  have hlam:0<lam:=(concentrationRate_compact_bounds hk₀ (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let S:=Real.exp H/lam
  let J:=(1/(lam*(η/2)))^2
  refine ⟨max PC (max PB (4*S/ρ)),Cb+Cc*J,hPC.trans_le (le_max_left _ _),by dsimp [J];positivity,?_⟩
  intro d hd a i k x hx δ
  have hrest:=(le_max_right _ _).trans hd
  have hp0:=zero_lt_one.trans d.hp
  let e:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
  have hRate:lam≤concentrationRate d.κ:=(concentrationRate_compact_bounds hk₀ d.hκ).2.1
  have hδ:0<δ:=Real.exp_pos _
  by_cases hz:ζ ‖x-d.ξ i‖=0
  · rw [hz,zero_mul,abs_zero,mul_zero];dsimp [J];positivity
  have hxloc:‖x-d.ξ i‖<7*ρ/2:=lt_of_not_ge (fun h=>hz (hcut _ h))
  have hs:δ≤S/d.p:=shifted_concentration_scale_reciprocal hp0 hlam hRate (d.hz i).1
  have hsmall:4*S≤d.p*ρ:=(div_le_iff₀ hρ).mp ((le_max_right _ _).trans hrest)
  have hδρ:δ≤ρ/4:=by
    apply hs.trans
    apply (div_le_iff₀ hp0).mpr
    linarith only [hsmall,mul_comm d.p ρ]
  have hball:ball x (2*δ)⊆Ω:=by
    intro y hy
    apply hinside d.ξ d.hξ i
    rw [mem_ball,dist_eq_norm] at hy ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub y x (d.ξ i)]
  have hc:=hcorr d ((le_max_left _ _).trans hd) a.closedPair a.c a.closedPair_solution
    a.closedPair_norm a.multiplierSmall i x hball
  have heq₁:closedDatumExtension a.closedPair.1=ᶠ[𝓝 x]a.φ:=by
    filter_upwards [ho.mem_nhds hx] with y hy using a.closedPair_eq.1 (subset_closure hy)
  have heq₂:closedDatumExtension a.closedPair.2=ᶠ[𝓝 x]a.ψ:=by
    filter_upwards [ho.mem_nhds hx] with y hy using a.closedPair_eq.2 (subset_closure hy)
  rw [heq₁.fderiv_eq,heq₂.fderiv_eq] at hc
  have hbnd:=hback d ((le_max_left _ _).trans hrest) i x hx
  have hdif:=actual_background_residual_C1 d
  have hu:=(hdif.1.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)
  have hv:=(hdif.2.1.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)
  have hφ:=((a.hφ.mono subset_closure).contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)
  have hψ:=((a.hψ.mono subset_closure).contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)
  have hgrad:|coordinatePartial (fun y=>(d.sumU y+a.φ y)+(d.sumV y+a.ψ y)) k x|≤
      (‖fderiv ℝ d.sumU x‖+‖fderiv ℝ d.sumV x‖)+(‖fderiv ℝ a.φ x‖+‖fderiv ℝ a.ψ x‖):=by
    rw [coordinatePartial_add (f:=fun y=>d.sumU y+a.φ y) (g:=fun y=>d.sumV y+a.ψ y)
      (hu.fun_add hφ) (hv.fun_add hψ),coordinatePartial_add hu hφ,coordinatePartial_add hv hψ]
    have bound (f:E→ℝ):|coordinatePartial f k x|≤‖fderiv ℝ f x‖:=classicalPartial_norm_le f k x
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
      (by linarith only [bound d.sumU,bound d.sumV,bound a.φ,bound a.ψ]))
  have hpe:d.p*e≤J:= (scaled_exponential_power_reciprocal hp0 hlam hRate hη).trans
    (div_le_self (sq_nonneg _) d.hp.le)
  rw [abs_mul]
  have hz₁:=mul_le_mul_of_nonneg_right (hζb ‖x-d.ξ i‖ (norm_nonneg _))
    (abs_nonneg (coordinatePartial (fun y=>(d.sumU y+a.φ y)+(d.sumV y+a.ψ y)) k x))
  rw [one_mul] at hz₁
  apply (mul_le_mul_of_nonneg_left (hz₁.trans hgrad) (mul_nonneg hp0.le hδ.le)).trans
  change δ*(‖fderiv ℝ a.φ x‖+‖fderiv ℝ a.ψ x‖)≤Cc*e at hc
  change d.p*δ*(‖fderiv ℝ d.sumU x‖+‖fderiv ℝ d.sumV x‖)≤Cb at hbnd
  nlinarith only [hbnd,mul_le_mul_of_nonneg_left hc hp0.le,mul_le_mul_of_nonneg_left hpe hCc.le]

end PlanarArxiv.Construction
