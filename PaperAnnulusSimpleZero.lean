import PaperAnnulusShellEstimate

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane

theorem simple_scalar_zero {u v d:ℝ} (huv:u<v) (hd:0<d) (f:ℝ→ℝ)
    (hf:∀t∈Icc u v,DifferentiableAt ℝ f t) (hder:∀t∈Icc u v,d ≤ deriv f t)
    (hu:f u<0) (hv:0<f v):∃s∈Ioo u v,f s=0 ∧ d ≤ deriv f s ∧ ∀t∈Icc u v,f t=0 ↔ t=s:=by
  have hc:ContinuousOn f (Icc u v):=fun _ ht=>(hf _ ht).continuousAt.continuousWithinAt
  have hmon:StrictMonoOn f (Icc u v):=strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    (fun t ht=>hd.trans_le (hder t (interior_subset ht)))
  obtain ⟨s,hs,hz⟩:=intermediate_value_Icc huv.le hc ⟨hu.le,hv.le⟩
  have hus:u<s:=lt_of_le_of_ne hs.1 (fun e=>hu.ne (e.symm ▸ hz))
  have hsv:s<v:=lt_of_le_of_ne hs.2 (fun e=>hv.ne' (e ▸ hz))
  exact ⟨s,⟨hus,hsv⟩,hz,hder s hs,fun t ht=>⟨fun h=>hmon.injOn ht hs (h.trans hz.symm),fun e=>e ▸ hz⟩⟩

/-- All exponent ratios have a single simple radial zero in the same
fixed shell about the critical circle; the slope is uniformly positive. -/
theorem shell_simple_zero {r b u v d k₀ k₁:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    (hru:r<u) (huv:u<v) (hvb:v<b) (hd:0<d)
    (hu:deriv (radialRobin hr hrb hg) u<0) (hv:0<deriv (radialRobin hr hrb hg) v)
    (hbnd:∀t∈Icc u v,d ≤ deriv (deriv (radialRobin hr hrb hg)) t)
    (F:EquivariantFamily (annulusDomain r b hr hrb) hg k₀ k₁ (singleShell u v)):
    ∃T:ℝ,F.P ≤ T ∧ ∀p (hp:F.P ≤ p),T ≤ p→∀κ:Icc k₀ k₁,
      let f:=axisValue ((F.A p hp).ambientForce κ)
      ∃s∈Ioo u v,f s=0 ∧ d/2 ≤ deriv f s ∧ ∀t∈Icc u v,f t=0 ↔ t=s:=by
  let R:=radialRobin hr hrb hg
  have hsmall:0 < min (d/2) (min (-deriv R u) (deriv R v)):=lt_min (half_pos hd) (lt_min (neg_pos.mpr hu) hv)
  have hlim:Tendsto (fun p:ℝ=>F.C*Real.log p/p) atTop (𝓝 0):=by
    have hh:=(Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul F.C
    simpa only [pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using hh
  obtain ⟨Q,hQ⟩:=eventually_atTop.mp (hlim.eventually (gt_mem_nhds hsmall))
  refine ⟨max F.P Q,le_max_left _ _,?_⟩
  intro p hp hpT κ f
  have hlt:=hQ p ((le_max_right _ _).trans hpT)
  have h (t:ℝ) (ht:t∈Icc u v):DifferentiableAt ℝ f t ∧ |f t-deriv R t| ≤ F.C*Real.log p/p ∧
      |deriv f t-deriv (deriv R) t| ≤ F.C*Real.log p/p:=shell_axis_estimate hr hrb hg hru hvb F hp κ ht
  apply simple_scalar_zero huv (half_pos hd) f (fun t ht=>(h t ht).1)
  · intro t ht
    have hh:=((neg_le_abs _).trans (h t ht).2.2).trans_lt (hlt.trans_le (min_le_left _ _))
    linarith [hbnd t ht]
  · have hh:=((le_abs_self _).trans (h u (left_mem_Icc.mpr huv.le)).2.1).trans_lt
      ((hlt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
    linarith
  · have hh:=((neg_le_abs _).trans (h v (right_mem_Icc.mpr huv.le)).2.1).trans_lt
      ((hlt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
    linarith

end PlanarArxiv.AnnularGreen
