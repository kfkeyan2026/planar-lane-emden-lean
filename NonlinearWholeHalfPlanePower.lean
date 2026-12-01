import NonlinearWholeHalfPlaneH2
import NonlinearExteriorH2Power

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The small scalar derivative estimate also controls the value by |t|,
so the estimate remains integrable on the entire half-plane. -/
theorem small_power_linear_value_bound {p A e:ℝ} (hp:2 < p) (hA:0 ≤ A)
    (hd:∀t:ℝ,|t| ≤ A → |deriv (fun s:ℝ=>(max s 0)^p) t| ≤ e)
    {t:ℝ} (ht:|t| ≤ A) : |(max t 0)^p| ≤ e*|t| := by
  have hc:=NonlinearFixedPoint.max_rpow_contDiff_two hp
  have hh:=Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_hx:x∈Icc (-A) A)=>(hc.differentiable (by norm_num)) x)
    (fun x hx=>by simpa only [Real.norm_eq_abs] using hd x (abs_le.mpr hx))
    (convex_Icc (-A) A) (show (0:ℝ)∈Icc (-A) A by constructor  <;> linarith)
    (abs_le.mp ht)
  have hp0:p≠0 := by linarith
  simpa only [max_self,Real.zero_rpow hp0,sub_zero,Real.norm_eq_abs] using hh

/-- Entire half-plane nonlinear sources from genuine compact H2 data.
The scalar zeroth order is controlled linearly at zero, so no finite
measure assumption and no artificial boundary zero extension is used. -/
theorem small_range_whole_halfPlane_power_W22_uniform {K:Set E} (hK:IsCompact K)
    {C k₀ k₁ M:ℝ} (hC:0  ≤  C) (hk₀:0  <  k₀) (hM:0  ≤  M) :
    ∃P D:ℝ,0  <  P ∧ 0  <  D ∧ ∀p κ:ℝ,P  ≤  p  →  κ∈Icc k₀ k₁  → 
      ∀u v:E → ℝ,ContDiffOn ℝ 2 u HP  →  ContDiffOn ℝ 2 v HP  → 
      ∀wu:DeGiorgi.MemW1pWitness 2 u HP,
      ∀wdu:∀i:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wu.weakGrad x i) HP,
      ∀wv:DeGiorgi.MemW1pWitness 2 v HP,
      ∀wdv:∀i:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wv.weakGrad x i) HP,
      u =ᵐ[volume.restrict HP] K.indicator u  → 
      v =ᵐ[volume.restrict HP] K.indicator v  → 
      (∀x∈HP,|u x|+|v x|  ≤  C/p)  → 
      HasActualW22Bound (fun x=>(max (v x) 0)^p) HP
        (D*Real.exp (-M*p)*(1+w22Size wu wdu+w22Size wv wdv)^2) ∧
      HasActualW22Bound (fun x=>(max (u x) 0)^(κ*p)) HP
        (D*Real.exp (-M*p)*(1+w22Size wu wdu+w22Size wv wdv)^2) := by
  obtain ⟨L,hL,hcomp⟩:=whole_halfPlane_composition_W22_uniform hK
  obtain ⟨P,hP,hscalar⟩:=uniform_small_power_two_jets (C:=C) (C₀:=0) (k₁:=k₁) hC (by norm_num) hk₀ hM
  let D:=25+4*L^2
  refine ⟨P,D,hP,by dsimp [D]; positivity,?_⟩
  intro p κ hp hκ u v hu hv wu wdu wv wdv hsu hsv hsmall
  obtain ⟨hp2,hq2,hs⟩:=hscalar p κ hp hκ
  let e:=Real.exp (-M*p)
  have he:0  ≤  e := (Real.exp_pos _).le
  have hA:0 ≤ C/p := div_nonneg hC (by linarith)
  have hder (U V:ℝ) (hh:|U|+|V| ≤ C/p) :
      (|deriv (fun t:ℝ=>(max t 0)^p) V| ≤ e ∧
        |deriv (deriv (fun t:ℝ=>(max t 0)^p)) V| ≤ e) ∧
      (|deriv (fun t:ℝ=>(max t 0)^(κ*p)) U| ≤ e ∧
        |deriv (deriv (fun t:ℝ=>(max t 0)^(κ*p))) U| ≤ e) := by
    have hh':=hs U V 0 0 hh (by simp) (by simp)
    simp only [add_zero] at hh'
    dsimp only [e]
    constructor  <;> constructor  <;>
      linarith [abs_nonneg ((max V 0)^p),abs_nonneg ((max U 0)^(κ*p)),
        abs_nonneg (deriv (fun t:ℝ=>(max t 0)^p) V),
        abs_nonneg (deriv (fun t:ℝ=>(max t 0)^(κ*p)) U),
        abs_nonneg (deriv (deriv (fun t:ℝ=>(max t 0)^p)) V),
        abs_nonneg (deriv (deriv (fun t:ℝ=>(max t 0)^(κ*p))) U)]
  have hvalV(t:ℝ)(ht:|t| ≤ C/p): |(max t 0)^p| ≤ e*|t| :=
    small_power_linear_value_bound hp2 hA (fun s hs=>
      (hder 0 s (by simpa only [abs_zero,zero_add] using hs)).1.1) ht
  have hvalU(t:ℝ)(ht:|t| ≤ C/p): |(max t 0)^(κ*p)| ≤ e*|t| :=
    small_power_linear_value_bound hq2 hA (fun s hs=>
      (hder s 0 (by simpa only [abs_zero,add_zero] using hs)).2.1) ht
  have hjV(x:E)(hx:x∈HP):
      |(max (v x) 0)^p| ≤ e*|v x| ∧
      |deriv (fun t:ℝ=>(max t 0)^p) (v x)| ≤ e ∧
      |deriv (deriv (fun t:ℝ=>(max t 0)^p)) (v x)| ≤ e :=
    ⟨hvalV _ (by linarith [hsmall x hx,abs_nonneg (u x)]),(hder _ _ (hsmall x hx)).1⟩
  have hjU(x:E)(hx:x∈HP):
      |(max (u x) 0)^(κ*p)| ≤ e*|u x| ∧
      |deriv (fun t:ℝ=>(max t 0)^(κ*p)) (u x)| ≤ e ∧
      |deriv (deriv (fun t:ℝ=>(max t 0)^(κ*p))) (u x)| ≤ e :=
    ⟨hvalU _ (by linarith [hsmall x hx,abs_nonneg (v x)]),(hder _ _ (hsmall x hx)).2⟩
  have hU:=hcomp (NonlinearFixedPoint.max_rpow_contDiff_two hq2) hu wu wdu hsu e e e he he he hjU
  have hV:=hcomp (NonlinearFixedPoint.max_rpow_contDiff_two hp2) hv wv wdv hsv e e e he he he hjV
  have estimate(s t:ℝ)(hs:0 ≤ s)(ht:0 ≤ t):
      e*s+24*e*s+4*e*(L*s)^2 ≤ D*e*(1+s+t)^2 := by
    have hs1:s ≤ (1+s+t)^2 := by nlinarith [sq_nonneg (s+t)]
    have hs2:s^2 ≤ (1+s+t)^2 := by nlinarith
    calc
      _=e*(25*s+4*L^2*s^2) := by ring
      _ ≤ e*(25*(1+s+t)^2+4*L^2*(1+s+t)^2) := by gcongr
      _=_ := by dsimp [D]; ring
  obtain ⟨a,ad,ha⟩:=hU
  obtain ⟨b,bd,hb⟩:=hV
  constructor
  · refine ⟨b,bd,hb.trans ?_⟩
    have hh:=estimate (w22Size wv wdv) (w22Size wu wdu) (w22Size_nonneg wv wdv) (w22Size_nonneg wu wdu)
    rw [show 1+w22Size wv wdv+w22Size wu wdu=1+w22Size wu wdu+w22Size wv wdv by ring] at hh
    exact hh
  · exact ⟨a,ad,ha.trans (estimate _ _ (w22Size_nonneg wu wdu) (w22Size_nonneg wv wdv))⟩

end RadialPower.Residual.Spatial
