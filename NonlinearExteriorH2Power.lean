import NonlinearHalfPlaneCompositionW22
import NonlinearExteriorPowerJets
import NonlinearCorrectionSourceClassical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual signed positive powers on a small exterior range have genuine W22
sources. Their scalar derivatives are proved exponentially small, and H2
supplies the required L4 gradient; no source-Hessian bound is assumed. -/
theorem small_range_halfPlane_power_W22_uniform {K:Set E} (hK:IsCompact K)
    {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hsub:Ω⊆UpperHalfPlane)
    {C k₀ k₁ M:ℝ} (hC:0 ≤ C) (hk₀:0 < k₀) (hM:0 ≤ M) :
    ∃P D:ℝ,0 < P ∧ 0 < D ∧ ∀p κ:ℝ,P ≤ p → κ∈Icc k₀ k₁ →
      ∀u v:E→ℝ,ContDiffOn ℝ 2 u UpperHalfPlane → ContDiffOn ℝ 2 v UpperHalfPlane →
      ∀wu:DeGiorgi.MemW1pWitness 2 u UpperHalfPlane,
      ∀wdu:∀i:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wu.weakGrad x i) UpperHalfPlane,
      ∀wv:DeGiorgi.MemW1pWitness 2 v UpperHalfPlane,
      ∀wdv:∀i:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wv.weakGrad x i) UpperHalfPlane,
      u =ᵐ[volume.restrict UpperHalfPlane] K.indicator u →
      v =ᵐ[volume.restrict UpperHalfPlane] K.indicator v →
      (∀x∈Ω,|u x|+|v x| ≤ C/p) →
      HasActualW22Bound (fun x=>(max (v x) 0)^p) Ω
        (D*Real.exp (-M*p)*(1+w22Size wu wdu+w22Size wv wdv)^2) ∧
      HasActualW22Bound (fun x=>(max (u x) 0)^(κ*p)) Ω
        (D*Real.exp (-M*p)*(1+w22Size wu wdu+w22Size wv wdv)^2) := by
  obtain ⟨L,hL,hcomp⟩:=halfPlane_compact_composition_W22_uniform hK
  obtain ⟨P,hP,hscalar⟩:=uniform_small_power_two_jets (C:=C) (C₀:=0) (k₁:=k₁) hC (by norm_num) hk₀ hM
  let V:ℝ:=(volume Ω).toReal^(1/2:ℝ)
  let D:=V+24+4*L^2
  have hV:0 ≤ V := by dsimp [V]; positivity
  have hD:0 < D := by dsimp [D]; positivity
  refine ⟨P,D,hP,hD,?_⟩
  intro p κ hp hκ u v hu hv wu wdu wv wdv hsu hsv hsmall
  obtain ⟨hp2,hq2,hs⟩:=hscalar p κ hp hκ
  let e:=Real.exp (-M*p)
  have he:0 ≤ e := (Real.exp_pos _).le
  have hj(x:E)(hx:x∈Ω):
      (|(max (v x) 0)^p| ≤ e ∧
        |deriv (fun t:ℝ=>(max t 0)^p) (v x)| ≤ e ∧
        |deriv (deriv (fun t:ℝ=>(max t 0)^p)) (v x)| ≤ e) ∧
      (|(max (u x) 0)^(κ*p)| ≤ e ∧
        |deriv (fun t:ℝ=>(max t 0)^(κ*p)) (u x)| ≤ e ∧
        |deriv (deriv (fun t:ℝ=>(max t 0)^(κ*p))) (u x)| ≤ e) := by
    have hh:=hs (u x) (v x) 0 0 (hsmall x hx) (by simp) (by simp)
    simp only [add_zero] at hh
    dsimp only [e]
    constructor <;> constructor <;> first | constructor <;> linarith [abs_nonneg ((max (v x) 0)^p),abs_nonneg ((max (u x) 0)^(κ*p)),abs_nonneg (deriv (fun t:ℝ=>(max t 0)^p) (v x)),abs_nonneg (deriv (fun t:ℝ=>(max t 0)^(κ*p)) (u x)),abs_nonneg (deriv (deriv (fun t:ℝ=>(max t 0)^p)) (v x)),abs_nonneg (deriv (deriv (fun t:ℝ=>(max t 0)^(κ*p))) (u x))] | linarith [abs_nonneg ((max (v x) 0)^p),abs_nonneg ((max (u x) 0)^(κ*p)),abs_nonneg (deriv (fun t:ℝ=>(max t 0)^p) (v x)),abs_nonneg (deriv (fun t:ℝ=>(max t 0)^(κ*p)) (u x)),abs_nonneg (deriv (deriv (fun t:ℝ=>(max t 0)^p)) (v x)),abs_nonneg (deriv (deriv (fun t:ℝ=>(max t 0)^(κ*p))) (u x))]
  have hU:=hcomp hΩ hb hsub (NonlinearFixedPoint.max_rpow_contDiff_two hq2) hu wu wdu hsu e e e he he he (fun x hx=>(hj x hx).2)
  have hW:=hcomp hΩ hb hsub (NonlinearFixedPoint.max_rpow_contDiff_two hp2) hv wv wdv hsv e e e he he he (fun x hx=>(hj x hx).1)
  have estimate(s t:ℝ)(hs:0 ≤ s)(ht:0 ≤ t):
      e*V+24*e*s+4*e*(L*s)^2 ≤ D*e*(1+s+t)^2 := by
    have hsq:1 ≤ (1+s+t)^2 := by nlinarith
    have hs1:s ≤ (1+s+t)^2 := by nlinarith [sq_nonneg (s+t)]
    have hs2:s^2 ≤ (1+s+t)^2 := by nlinarith
    calc
      _ = e*(V+24*s+4*L^2*s^2) := by ring
      _ ≤ e*(V*(1+s+t)^2+24*(1+s+t)^2+4*L^2*(1+s+t)^2) := by
        gcongr
        nlinarith
      _ = _ := by dsimp [D]; ring
  obtain ⟨a,ad,ha⟩:=hU
  obtain ⟨b,bd,hb'⟩:=hW
  constructor
  · refine ⟨b,bd,hb'.trans ?_⟩
    have hh:=estimate (w22Size wv wdv) (w22Size wu wdu) (w22Size_nonneg wv wdv) (w22Size_nonneg wu wdu)
    rw [show 1+w22Size wv wdv+w22Size wu wdu=1+w22Size wu wdu+w22Size wv wdv by ring] at hh
    exact hh
  · exact ⟨a,ad,ha.trans (estimate _ _ (w22Size_nonneg wu wdu) (w22Size_nonneg wv wdv))⟩

end RadialPower.Residual.Spatial
