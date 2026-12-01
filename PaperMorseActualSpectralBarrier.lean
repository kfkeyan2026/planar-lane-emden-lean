import PaperMorseSpectralCoreCapture
import PaperBarrierActualPotential
import PaperSharpActualPotentialDifference

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.LinearBarrier RadialPower.NonlinearFixedPoint
open Matching Geometric ProjectionCell Residual ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The real matched-background barrier absorbs the true nonlinear
correction uniformly before the background and the spectral parameter are
chosen. The boundary remains the original C2,alpha boundary. -/
theorem uniform_actual_sharp_spectral_barrier {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hη:0<η) (hM:0<M) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃(w:E→ℝ)(R U c P:ℝ),1≤R ∧0<U ∧0<c ∧0<P ∧
      ContDiffOn ℝ 2 w (closure Ω) ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ‖z‖≤M*(Real.exp (-(d.p*concentrationRate d.κ)))^η→
      ∀lam:ℝ,lam≤1→
      let δ:=fun i=>Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      ∀x∈exteriorDomain Ω R δ d.ξ,
        ContDiffAt ℝ 2 (barrier w σ R δ d.ξ) x ∧
        1≤barrier w σ R δ d.ξ x ∧barrier w σ R δ d.ξ x≤U ∧
        c*residualWeight σ δ d.ξ x≤-Laplacian.laplacian (barrier w σ R δ d.ξ) x-
          (lam*d.sharpPotentialU z x+lam*d.sharpPotentialV z x)*barrier w σ R δ d.ξ x := by
  have hm2:2 < m:=by linarith
  obtain ⟨w,R,U,c,P₀,hR,hU,hc,hP₀,hw,_hPw,_hz,hbar⟩:=
    uniform_actual_projected_barrier hΩ hb hg hholder hα hα1 hJ hk₀ hk hσ hm hρ hH hCg hCr hK hinside
  obtain ⟨P₁,C,hP₁,hC,hdiff⟩:=actual_sharp_potential_difference hΩ hb hg hholder hα hα1
    hJ hk₀ hk hm2 hm.le hρ hH hCg hCr hη hM hK hinside
  obtain ⟨P₂,_hP₂,hsmall⟩:=actual_concentration_contraction_threshold
    (M:=C*U) (D:=0) (C₀:=c/2) hk₀ hk hη (mul_pos hC hU) (by norm_num) (half_pos hc)
  refine ⟨w,R,U,c/2,max P₀ (max P₁ P₂),hR,hU,half_pos hc,
    hP₀.trans_le (le_max_left _ _),hw,?_⟩
  intro d hd z hz lam hlam
  dsimp only
  have hd₀:P₀≤d.p:=(le_max_left _ _).trans hd
  have hd₁:P₁≤d.p:=(le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hd₂:P₂≤d.p:=(le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hp0:0<d.p:=by linarith [d.hp]
  let a:ℝ:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
  have ha:0<a:=Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hs:(C*d.p*a)*U≤c/2:=by
    have hh:=(hsmall d.p d.κ hd₂ d.hκ).2.1
    have hh':(C*U*a)*d.p≤c/2:=(le_div_iff₀ hp0).mp hh
    nlinarith only [hh']
  have hbdata:=(hbar d.p d.κ hd₀ d.hκ).2.2 d.hp d.hq d.ξ d.hξ d.z d.hz
    d.RU d.RV d.hspec d.hmatch d.herr d.hrem
  have hdf:=(hdiff d hd₁ z hz).1
  intro x hx
  obtain ⟨hb2,hb1,hbU,hbL⟩:=hbdata x hx
  refine ⟨hb2,hb1,hbU,?_⟩
  have hsu:0≤d.sharpPotentialU z x:=mul_nonneg hp0.le (Real.rpow_nonneg (le_max_right _ _) _)
  have hsv:0≤d.sharpPotentialV z x:=mul_nonneg (by linarith [d.hq]) (Real.rpow_nonneg (le_max_right _ _) _)
  have hmaj:d.sharpPotentialU z x+d.sharpPotentialV z x≤d.potentialU x+d.potentialV x+
      C*d.p*a*residualWeight σ (fun i=>Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))) d.ξ x:=by
    have hh:=hdf x hx.1
    have hu:=le_abs_self (d.sharpPotentialU z x-d.potentialU x)
    have hv:=le_abs_self (d.sharpPotentialV z x-d.potentialV x)
    change _≤C*d.p*a*_ at hh
    linarith
  have hh:=MorseSphere.spectral_barrier_perturbation
    (a:=(d.sharpPotentialU z x+d.sharpPotentialV z x)/2)
    (by positivity) (zero_le_one.trans (residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1)
    (zero_le_one.trans hb1) hbU (by positivity : 0≤C*d.p*a) hlam
    (by simpa only [ActualLinearBackground.potentialU, ActualLinearBackground.potentialV,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] using hmaj)
    hbL hs
  convert! hh using 1
  ring

end PlanarArxiv.Construction
