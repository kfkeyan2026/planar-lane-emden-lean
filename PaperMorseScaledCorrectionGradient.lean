import PaperMorseCoreGradientTest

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

theorem actual_correction_gradient_on_scaled_disks {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x) (hα:0<α) (hα₁:α<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2+σ < m)
    (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ₂:σ≤2) (hη:0<η) (hη₁:η<1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hM:0<M) (hCc:0≤Cc):
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀d:ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c→
      ‖z‖≤M*a→(∑j,|c j|)≤Cc*a/d.p→∀i x,let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
        ball x (2*δ)⊆Ω→δ*(‖fderiv ℝ (closedDatumExtension z.1:E→ℝ) x‖+
                            ‖fderiv ℝ (closedDatumExtension z.2:E→ℝ) x‖)≤C*a:=by
  obtain ⟨P,D,hP,hD,hΔ⟩:=actual_nonlinear_laplacian_small ho hb hg hholder hα hα₁ hJ hk₀ hk hm hρ hH hCg hCr
    hK hinside hsep hσ hσ₂ hη hη₁ hηm hχb hχ hnear hM hCc
  obtain ⟨G,hG,hgrad⟩:=actual_scaled_interior_gradient_bound
  let W:=Real.exp (2*H)+N*Real.exp (4*H)
  have hW:0<W:=by dsimp [W];positivity
  refine ⟨P,2*(G*(M+D*W)),hP,by positivity,?_⟩
  intro d hd z c a F hs hz hc i x δ hx
  obtain ⟨hu,hv,hL⟩:=hΔ d hd z c hs hz hc
  have ha:0≤a:=Real.rpow_nonneg (Real.exp_nonneg _) _
  have ht:=small_scaled_gradient_of_weight (Ω:=Ω) (zero_lt_one.trans d.hp).le (hk₀.trans_le d.hκ.1)
    (by linarith : 0≤2+σ) (fun j=>(d.z j).1) (fun j=>(d.hz j).1) d.ξ M D hM.le hD.le G hG hgrad ha
  have bound (w:closure Ω →ᵇ ℝ) (hw:‖w‖≤‖z‖) (y:E) (hy:y∈Ω):|closedDatumExtension w y|≤M*a:=by
    rw [closedDatumExtension_apply _ y (subset_closure hy)]
    exact (w.norm_coe_le_norm _).trans (hw.trans hz)
  have hu':=ht _ hu (bound _ (norm_fst_le z)) (fun y hy=>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hL y hy)) i x hx
  have hv':=ht _ hv (bound _ (norm_snd_le z)) (fun y hy=>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hL y hy)) i x hx
  dsimp only [W,δ]
  linarith only [hu',hv']

end PlanarArxiv.Construction
