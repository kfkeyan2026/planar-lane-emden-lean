import PaperMorseTangentTransport
import PaperMorseLocalizedGradient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Matching ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem scalar_center_tangent_bounds {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCc:0 < Ccorr)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ ζ:ℝ→ℝ} (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hχcut:∀s,2*ρ ≤ s→χ s=0)
    (hζ:ContDiff ℝ ∞ ζ) (hζabs:∀s≥0,|ζ s| ≤ 1)
    (hone:∀s,0 ≤ s→s ≤ 13*ρ/4→ζ s=1) (hcut:∀s,7*ρ/2 ≤ s→ζ s=0) :
    ∃P Ct Cb:ℝ,0<P ∧ 0<Ct ∧ 0<Cb ∧ ∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∀G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
      ∀B:NondegenerateActualFamily A G hχ,∀κ:Icc k₀ k₁,∀ξ:K,
      (ξ:Fin N→E)∈interior K → ∀ν:Fin N×Fin 2,
      let t:=fderiv ℝ (B.T κ) ξ (configurationCoordinateDirection ν.1 ν.2)
      let T:=fun x:E=>closedDatumExtension t.1.1 x+closedDatumExtension t.1.2 x
      let d:=A.d (κ,ξ)
      let a:=A.a (κ,ξ)
      let δ:=Real.exp (-(p*concentrationRate κ+(d.z ν.1).1))
      ∀w:E→ℝ,EqOn (fun x=>d.sumU x+a.φ x) w Ω → EqOn (fun x=>d.sumV x+a.ψ x) w Ω →
      (∀x∈Ω,|T x+ζ ‖x-d.ξ ν.1‖*(2*coordinatePartial w ν.2 x)|≤Ct/p) ∧
      (∀x∈closure Ω,|p*δ*T x|≤Cb):=by
  obtain ⟨PT,Ct,hPT,hCt,hT⟩:=actual_center_tangent_transport hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCc hK hsub hinside hsep hσ hσ2 hη hη1 hηm
    hχ01 hχ hnear hχone hχcut hζ hζabs hone hcut
  have hχb:∀s,|χ s|≤1:=fun s=>by rw [abs_of_nonneg (hχ01 s).1];exact (hχ01 s).2
  obtain ⟨PG,Cg₁,_,hCg₁,hgrad⟩:=actual_localized_total_gradient_bound hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep hσ hσ2 hη hη1 hηm hχb (hχ.of_le (by norm_num))
    hnear hCc hζabs hcut
  refine ⟨max PT PG,Ct,Ct*Real.exp H+Cg₁,hPT.trans_le (le_max_left _ _),hCt,by positivity,?_⟩
  intro p hp A G B κ ξ hξ ν t T d a δ w hU hV
  have hdp:d.p=p:=A.hdp _
  have hdk:d.κ=κ:=A.hdk _
  have hp0:0<p:=hdp ▸ zero_lt_one.trans d.hp
  have hδ:0<δ:=Real.exp_pos _
  let f:=fun y=>(d.sumU y+a.φ y)+(d.sumV y+a.ψ y)
  have ht (x:E) (hx:x∈Ω):|T x+ζ ‖x-d.ξ ν.1‖*coordinatePartial f ν.2 x|≤Ct/p:=by
    simpa only [T,t,closedDatumExtension_apply _ x (subset_closure hx)] using
      hT p ((le_max_left _ _).trans hp) A G B κ ξ hξ ν x hx
  have hder (x:E) (hx:x∈Ω):coordinatePartial f ν.2 x=2*coordinatePartial w ν.2 x:=by
    have hwu:(fun y=>d.sumU y+a.φ y)=ᶠ[𝓝 x]w:=by filter_upwards [hΩ.mem_nhds hx] with y hy using hU hy
    have hww:f=ᶠ[𝓝 x]fun y=>w y+w y:=by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact congrArg₂ (·+·) (hU hy) (hV hy)
    have hw:DifferentiableAt ℝ w x:=(((a.correctedU_C1.mono subset_closure).contDiffAt
      (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).congr_of_eventuallyEq hwu.symm
    change fderiv ℝ f x _=_
    rw [hww.fderiv_eq]
    change coordinatePartial (fun y=>w y+w y) ν.2 x=_
    rw [coordinatePartial_add hw hw];ring
  refine ⟨fun x hx=>by rw [←hder x hx];exact ht x hx,?_⟩
  apply le_on_closure
  · intro x hx
    have hpG:PG≤d.p:=hdp ▸ (le_max_right _ _).trans hp
    have hg':=hgrad d hpG a ν.1 ν.2 x hx
    change d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z ν.1).1))*|ζ ‖x-d.ξ ν.1‖*coordinatePartial f ν.2 x|≤Cg₁ at hg'
    rw [hdp,hdk] at hg'
    change p*δ*|ζ ‖x-d.ξ ν.1‖*coordinatePartial f ν.2 x|≤Cg₁ at hg'
    have bound:|T x|≤Ct/p+|ζ ‖x-d.ξ ν.1‖*coordinatePartial f ν.2 x|:=by
      simpa only [add_neg_cancel_right] using
        (abs_add_le (T x+ζ ‖x-d.ξ ν.1‖*coordinatePartial f ν.2 x)
          (-(ζ ‖x-d.ξ ν.1‖*coordinatePartial f ν.2 x))).trans (add_le_add (ht x hx) (le_of_eq (abs_neg _)))
    have hscale:=actual_scale_le_exp_bound hk₀ d ν.1
    rw [hdp,hdk] at hscale
    rw [abs_mul,abs_of_pos (mul_pos hp0 hδ)]
    calc
      _≤p*δ*(Ct/p+|ζ ‖x-d.ξ ν.1‖*coordinatePartial f ν.2 x|):=mul_le_mul_of_nonneg_left bound (by positivity)
      _=Ct*δ+p*δ*|ζ ‖x-d.ξ ν.1‖*coordinatePartial f ν.2 x|:=by field_simp
      _≤_:=add_le_add (mul_le_mul_of_nonneg_left hscale hCt.le) hg'
  · exact (continuous_const.mul ((closedDatumExtension t.1.1).continuous.add
      (closedDatumExtension t.1.2).continuous)).abs.continuousOn
  · exact continuousOn_const

end PlanarArxiv.Construction
