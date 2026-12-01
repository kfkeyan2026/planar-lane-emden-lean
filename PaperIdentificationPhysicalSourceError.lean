import PaperIdentificationGreenAffine
import PaperIdentificationActualCells

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialPower.ProjectionCell
open RadialPower.ProjectedLinear
local notation "Plane" => PlanarPDE.Plane

theorem physical_source_error_rescaling {p δ B R:ℝ} (hp:0<p) (hδ:0<δ) (hB:0<B)
    (w:Plane→ℝ) (v:ℝ→ℝ) (ξ:Plane) (hw:∀z∈ball ξ R,0≤w z) (z:Plane) :
    (ball ξ R).indicator (fun x=>(w x)^p) z-
        (max ((B/p)*(p+v (δ⁻¹*‖z-ξ‖))) 0)^p=
      B^p*((ball (0:Plane) (R/δ)).indicator
        (fun y=>powerSource p (p*(w (ξ+δ • y)/B-1))) (δ⁻¹ • (z-ξ))-
          powerSource p (v ‖δ⁻¹ • (z-ξ)‖)) := by
  have hz:ξ+δ • (δ⁻¹ • (z-ξ))=z:=by
    rw [smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
    abel
  have hn:‖δ⁻¹ • (z-ξ)‖=δ⁻¹*‖z-ξ‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
  have hmem:(δ⁻¹ • (z-ξ))∈ball (0:Plane) (R/δ) ↔ z∈ball ξ R:=by
    simpa only [hz] using (affine_core_mem_iff hδ ξ (δ⁻¹ • (z-ξ)) R).symm
  rw [positive_power_physical_rescaling hB hp,hn,mul_sub]
  congr 1
  by_cases hb:z∈ball ξ R
  · rw [indicator_of_mem hb,indicator_of_mem (hmem.mpr hb),hz]
    have he:1+p*(w z/B-1)/p=w z/B:=by field_simp; ring
    rw [powerSource,he,max_eq_left (div_nonneg (hw z hb) hB.le),Real.div_rpow (hw z hb) hB.le]
    field_simp [(Real.rpow_pos_of_pos hB p).ne']
  · rw [indicator_of_notMem hb,indicator_of_notMem (fun hh=>hb (hmem.mp hh)),mul_zero]

theorem actual_physical_source_error_identity {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n)
    {R:ℝ} (n:ℕ) (hball:ball (ξ n) R⊆D.region)
    (hA:0<peakA Z ξ n) (hB:0<peakB Z ξ n) (hδ:0<peakScale Z ξ n)
    (hbalU:(peakScale Z ξ n)^2*q n*(peakB Z ξ n)^(p n)/peakA Z ξ n=1)
    (hbalV:(peakScale Z ξ n)^2*p n*(peakA Z ξ n)^(q n)/peakB Z ξ n=1) :
    (fun z=>(ball (ξ n) R).indicator (fun x=>((Z n).v x)^(p n)) z-
      (max (actualRadialCellV Z ξ hp hq n z) 0)^(p n))=
      (fun z=>(peakA Z ξ n/q n)*((peakScale Z ξ n)^2)⁻¹*
        actualCoreSourceErrorU Z ξ hp hq R n ((peakScale Z ξ n)⁻¹ • (z-ξ n))) ∧
    (fun z=>(ball (ξ n) R).indicator (fun x=>((Z n).u x)^(q n)) z-
      (max (actualRadialCellU Z ξ hp hq n z) 0)^(q n))=
      (fun z=>(peakB Z ξ n/p n)*((peakScale Z ξ n)^2)⁻¹*
        actualCoreSourceErrorV Z ξ hp hq R n ((peakScale Z ξ n)⁻¹ • (z-ξ n))) := by
  have hcU:(peakB Z ξ n)^(p n)=(peakA Z ξ n/q n)*((peakScale Z ξ n)^2)⁻¹:=by
    have hh:=(div_eq_one_iff_eq hA.ne').mp hbalU
    field_simp [hδ.ne',(zero_lt_one.trans (hq n)).ne']
    nlinarith only [hh]
  have hcV:(peakA Z ξ n)^(q n)=(peakB Z ξ n/p n)*((peakScale Z ξ n)^2)⁻¹:=by
    have hh:=(div_eq_one_iff_eq hB.ne').mp hbalV
    field_simp [hδ.ne',(zero_lt_one.trans (hp n)).ne']
    nlinarith only [hh]
  constructor
  · funext z
    have hh:=physical_source_error_rescaling (zero_lt_one.trans (hp n)) hδ hB (Z n).v
      (sameCenterRadial Z ξ hp hq n).v (ξ n)
      (fun x hx=>((Z n).positive_v x (hball hx)).le) z
    rw [hcU] at hh
    exact hh
  · funext z
    have hh:=physical_source_error_rescaling (zero_lt_one.trans (hq n)) hδ hA (Z n).u
      (sameCenterRadial Z ξ hp hq n).u (ξ n)
      (fun x hx=>((Z n).positive_u x (hball hx)).le) z
    rw [hcV] at hh
    exact hh

end PlanarArxiv.Multicore
