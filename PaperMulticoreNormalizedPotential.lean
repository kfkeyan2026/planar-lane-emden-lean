import PaperMulticoreFarLogSource
import PaperMulticoreLogAffine

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

/-- The actual physical Green representation becomes the centered
logarithmic potential of the exact normalized source. The remainder is
bounded by the actual normalized total source mass, not by a tail
hypothesis or a presumed asymptotic profile. -/
theorem normalized_centered_potential_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {L : Set Plane} (hL : IsCompact L) (hLD : L⊆D.region) :
    ∃C>0,∀{p q δ A B : ℝ},0<p→0<q→0<δ→0<A→0<B→
      δ^2*q*B^p/A=1→∀w u:Plane→ℝ,ContinuousOn w (closure D.region)→
      (∀z∈D.region,0≤w z)→EqOn u (potential D hg (fun z=>(w z)^p)) (closure D.region)→
      ∀ξ∈L,∀r>0,ball ξ (2*r)⊆D.region→∀y:Plane,‖y‖≤r/δ→ξ+δ • y∈L→
      |q*(u (ξ+δ • y)/A-u ξ/A)-
        (1/(2*Real.pi))*(∫z in ball (0:Plane) (2*r/δ),
          (Real.log ‖z‖-Real.log ‖y-z‖)*RadialPower.powerSource p (p*(w (ξ+δ • z)/B-1)))|≤
        C*(q/A)*(∫z in D.region,(w z)^p) := by
  obtain ⟨C,hC,hbound⟩ := centered_potential_local_bound D hg hL hLD
  refine ⟨C,hC,?_⟩
  intro p q δ A B hp hq hδ hA hB hbal w u hw hw0 hrep ξ hξ r hr hball y hy hx
  have hxr : ‖ξ+δ • y-ξ‖≤r := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    have hh := (le_div_iff₀ hδ).mp hy
    nlinarith
  obtain ⟨_hi,herr⟩ := hbound (fun z=>(w z)^p)
    (hw.rpow_const (fun _ _=>Or.inr hp.le)) (fun z hz=>Real.rpow_nonneg (hw0 z hz) _)
    (ξ+δ • y) hx ξ hξ r hr hxr hball
  rw [←hrep (subset_closure (hLD hx)),←hrep (subset_closure (hLD hξ))] at herr
  have he := normalized_log_power_integral hp hδ hA hB hbal w ξ y
    (fun z hz=>hw0 z (hball hz))
  have hpos : 0≤q/A := (div_pos hq hA).le
  have hid : q*(u (ξ+δ • y)/A-u ξ/A)-
      (1/(2*Real.pi))*(∫z in ball (0:Plane) (2*r/δ),
        (Real.log ‖z‖-Real.log ‖y-z‖)*RadialPower.powerSource p (p*(w (ξ+δ • z)/B-1)))=
      (q/A)*((u (ξ+δ • y)-u ξ)-
        (∫z in ball ξ (2*r),(Real.log ‖ξ-z‖-Real.log ‖ξ+δ • y-z‖)/(2*Real.pi)*(w z)^p)) := by
    rw [←he]
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div]
    ring
  rw [hid,abs_mul,abs_of_nonneg hpos]
  exact (mul_le_mul_of_nonneg_left herr hpos).trans_eq (by ring)

end PlanarArxiv.Multicore
