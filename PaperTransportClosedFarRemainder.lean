import PaperTransportOriginalDataClauses
import PaperTransportFarFamilyRemainder
import PaperTransportClosedSubtractionJets
import ProjectionRemainderLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction.TransportData
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell Residual
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

structure ClosedFarEstimates {n : ℕ} (Ω : Set Plane) (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (z : (Fin n→Plane)→Fin n→ℝ×ℝ) (RU RV : (Fin n→Plane)→Fin n→Plane→ℝ)
    (ξ v : Fin n→Plane) (m ρ C : ℝ) : Prop where
  jets : ∀j : Fin n,∃DU DV : Plane→ℝ,
    ContDiffOn ℝ 1 DU (closure Ω) ∧ ContDiffOn ℝ 1 DV (closure Ω) ∧
    ∀x∈closure Ω,ρ≤‖x-ξ j‖ →
      let FU:=fun t : ℝ=>fun y=>physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j) y-RU (ξ+t • v) j y
      let FV:=fun t : ℝ=>fun y=>physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j) y-RV (ξ+t • v) j y
      HasDerivAt (fun t=>FU t x) (DU x) 0 ∧
      HasDerivAt (fun t=>FV t x) (DV x) 0 ∧
      HasDerivAt (fun t=>fderivWithin ℝ (FU t) (closure Ω) x) (fderivWithin ℝ DU (closure Ω) x) 0 ∧
      HasDerivAt (fun t=>fderivWithin ℝ (FV t) (closure Ω) x) (fderivWithin ℝ DV (closure Ω) x) 0 ∧
      |DU x|+‖fderivWithin ℝ DU (closure Ω) x‖+|DV x|+‖fderivWithin ℝ DV (closure Ω) x‖≤
        C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p

theorem ClosedFarEstimates.toFarEstimates {n : ℕ} {Ω : Set Plane} (hΩ : IsOpen Ω)
    {p κ : ℝ} {hp : 1<p} {hq : 1<κ*p}
    {z : (Fin n→Plane)→Fin n→ℝ×ℝ} {RU RV : (Fin n→Plane)→Fin n→Plane→ℝ}
    {ξ v : Fin n→Plane} {m ρ C : ℝ}
    (h : ClosedFarEstimates Ω p κ hp hq z RU RV ξ v m ρ C) :
    FarEstimates Ω p κ hp hq z RU RV ξ v m ρ C := by
  constructor
  intro j
  obtain ⟨DU,DV,hDU,hDV,hh⟩ := h.jets j
  refine ⟨DU,DV,hDU,hDV,?_⟩
  intro x hx hfar
  have hn : closure Ω∈𝓝 x := mem_of_superset (hΩ.mem_nhds hx) subset_closure
  simpa only [fderivWithin_of_mem_nhds hn] using hh x (subset_closure hx) hfar

/-- The same physical tails and harmonic family give closed-domain parameter
jets, including points on the original boundary. -/
theorem closed_far_remainder_of_actual_jets {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (z : (Fin n→Plane)→Fin n→ℝ×ℝ) (RU RV : (Fin n→Plane)→Fin n→Plane→ℝ)
    (ζ χ : ℝ→ℝ) (ξ v : Fin n→Plane) {m σ η ρ C Ct : ℝ} (hρ : 0<ρ)
    (hData : Estimates hΩ hb hgraph p κ hp hq z RU RV ζ ξ v χ m σ η C)
    (hR : ∀j,∀ᶠt in 𝓝 (0:ℝ),ContDiffOn ℝ 1 (RU (ξ+t • v) j) (closure Ω) ∧
      ContDiffOn ℝ 1 (RV (ξ+t • v) j) (closure Ω))
    (hTail : ∀j : Fin n,∃DU DV : Plane→ℝ,ContDiff ℝ 2 DU ∧ ContDiff ℝ 2 DV ∧
      ∀x∈closure Ω,ρ≤‖x-ξ j‖ →
        let FU:=fun t : ℝ=>physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
          (z (ξ+t • v) j).1 ((ξ+t • v) j)
        let FV:=fun t : ℝ=>physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
          (z (ξ+t • v) j).1 ((ξ+t • v) j)
        HasDerivAt (fun t=>FU t x) (DU x) 0 ∧ HasDerivAt (fun t=>FV t x) (DV x) 0 ∧
        HasDerivAt (fun t=>fderiv ℝ (FU t) x) (fderiv ℝ DU x) 0 ∧
        HasDerivAt (fun t=>fderiv ℝ (FV t) x) (fderiv ℝ DV x) 0 ∧
        |DU x|+‖fderiv ℝ DU x‖+|DV x|+‖fderiv ℝ DV x‖≤
          Ct*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) :
    ClosedFarEstimates Ω p κ hp hq z RU RV ξ v m ρ (Ct+C) := by
  constructor
  intro j
  obtain ⟨TU,TV,hTU,hTV,hT⟩:=hTail j
  obtain ⟨HU,HV,hHU,hHV,hH⟩:=hData.harmonic_jets j
  refine ⟨TU-HU,TV-HV,((hTU.of_le (by norm_num)).contDiffOn).sub hHU,
    ((hTV.of_le (by norm_num)).contDiffOn).sub hHV,?_⟩
  intro x hx hfar
  have hxcl : x∈closure Ω:=hx
  have hUD := BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hgraph x hx
  have hneq : x≠ξ j := by intro he; simp only [he,sub_self,norm_zero] at hfar; linarith
  have hne : ∀ᶠt in 𝓝 (0:ℝ),x≠(ξ+t • v) j := by
    have hc : ContinuousAt (fun t : ℝ=>x-(ξ+t • v) j) 0:=by fun_prop
    have hh:=hc.eventually (isOpen_compl_singleton.mem_nhds
      (show x-(ξ+(0:ℝ) • v) j≠0 by simpa using sub_ne_zero.mpr hneq))
    exact hh.mono (fun t ht=>sub_ne_zero.mp ht)
  have hdiff : ∀ᶠt in 𝓝 (0:ℝ),
      DifferentiableAt ℝ (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) x ∧
      DifferentiableAt ℝ (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) x ∧
      DifferentiableWithinAt ℝ (RU (ξ+t • v) j) (closure Ω) x ∧
      DifferentiableWithinAt ℝ (RV (ξ+t • v) j) (closure Ω) x := by
    filter_upwards [hne,hR j] with t ht hr
    have htail:=physical_remainders_contDiffAt_three
      (matchedProfile p κ (z (ξ+t • v) j).2 hp hq) hp hq (z (ξ+t • v) j).1 ((ξ+t • v) j) x ht
    exact ⟨htail.1.differentiableAt (by norm_num),htail.2.differentiableAt (by norm_num),
      hr.1.differentiableOn one_ne_zero x hxcl,
      hr.2.differentiableOn one_ne_zero x hxcl⟩
  have hTUd : DifferentiableAt ℝ TU x:=hTU.differentiable (by norm_num) x
  have hTVd : DifferentiableAt ℝ TV x:=hTV.differentiable (by norm_num) x
  have hHUd := hHU.differentiableOn one_ne_zero x hxcl
  have hHVd := hHV.differentiableOn one_ne_zero x hxcl
  have ht:=hT x hx hfar
  have hh:=hH x hxcl
  have hu:=subtracted_closed_spatial_jets_hasDerivAt hUD _ _ TU HU
    (hdiff.mono (fun _ h=>⟨h.1,h.2.2.1⟩)) hTUd hHUd ht.1 hh.1 ht.2.2.1 hh.2.2.1
  have hv:=subtracted_closed_spatial_jets_hasDerivAt hUD _ _ TV HV
    (hdiff.mono (fun _ h=>⟨h.2.1,h.2.2.2⟩)) hTVd hHVd ht.2.1 hh.2.1 ht.2.2.2.1 hh.2.2.2.1
  refine ⟨hu.1,hv.1,hu.2,hv.2,?_⟩
  have hhb:=hh.2.2.2.2.1
  simp only [Pi.sub_apply,fderivWithin_sub hUD hTUd.differentiableWithinAt hHUd,
    fderivWithin_sub hUD hTVd.differentiableWithinAt hHVd,
    hTUd.fderivWithin hUD,hTVd.fderivWithin hUD]
  calc
    _≤(|TU x|+‖fderiv ℝ TU x‖+|TV x|+‖fderiv ℝ TV x‖)+
      (|HU x|+‖fderivWithin ℝ HU (closure Ω) x‖+|HV x|+‖fderivWithin ℝ HV (closure Ω) x‖) := by
        linarith [abs_sub (TU x) (HU x),abs_sub (TV x) (HV x),
          norm_sub_le (fderiv ℝ TU x) (fderivWithin ℝ HU (closure Ω) x),norm_sub_le (fderiv ℝ TV x) (fderivWithin ℝ HV (closure Ω) x)]
    _≤Ct*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p+
      C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p:=add_le_add ht.2.2.2.2 hhb
    _=(Ct+C)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p:=by ring

end PlanarArxiv.Construction.TransportData
