import PaperFiniteSuperlevelEnergyZero
import PaperFiniteSuperlevelNormalizedMeasures

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- At the inverse-energy normalization, both true nonlinear sources vanish
uniformly off the prescribed finite set, although P E has not been bounded. -/
theorem finite_superlevel_inverse_energy_sources_decay (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {M:ℝ} (hM:0 ≤ M)
    (hu:∀n,∀x∈D.region,(Z n).u x ≤ M) (hv:∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F:Finset (closure D.region)) (hF:∀a∈F,(a:Plane)∈D.region)
    (hfinite:FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).v))
    {K:Set Plane} (hK:IsCompact K) (hKD:K⊆closure D.region) (hKF:∀a∈F,(a:Plane)∉K) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K∩D.region,
      |(solutionEnergy (Z n))⁻¹*((Z n).v x)^(p n)|<ε ∧
      |(solutionEnergy (Z n))⁻¹*((Z n).u x)^(q n)|<ε := by
  classical
  have hp0 n : 0<p n := by linarith [hp n]
  have hq0 n : 0<q n := by linarith [hq n]
  have hop := finite_superlevel_opposite_condition D hg hconn p q hp0 hq0 hpt hqt Z hM hu hv F hF hfinite
  have hKS : K⊆closure D.region\(F.image Subtype.val:Set Plane) := by
    intro x hx
    refine ⟨hKD hx,?_⟩
    intro hxf
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hxf
    exact hKF a ha (he.symm ▸ hx)
  obtain ⟨C,hC,hbudget⟩ := solution_inverse_energy_exponent_budget D hg hconn p q hpt hqt Z
  have hV := finite_superlevel_scaled_source_decay hfinite hv
    (fun n x hx=>(Z n).positive_v x hx |>.le) p (fun n=>(solutionEnergy (Z n))⁻¹) hpt hC
    (hbudget.mono fun _ h=>⟨(inv_pos.mpr h.1).le,h.2.1⟩) hK hKS
  have hU := finite_superlevel_scaled_source_decay hop hu
    (fun n x hx=>(Z n).positive_u x hx |>.le) q (fun n=>(solutionEnergy (Z n))⁻¹) hqt hC
    (hbudget.mono fun _ h=>⟨(inv_pos.mpr h.1).le,h.2.2⟩) hK hKS
  intro ε hε
  filter_upwards [hV ε hε,hU ε hε] with n hn hm x hx
  exact ⟨hn x hx,hm x hx⟩

theorem finite_superlevel_inverse_energy_powers_decay (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {M:ℝ} (hM:0 ≤ M)
    (hu:∀n,∀x∈D.region,(Z n).u x ≤ M) (hv:∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F:Finset (closure D.region)) (hF:∀a∈F,(a:Plane)∈D.region)
    (hfinite:FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).v))
    {K:Set Plane} (hK:IsCompact K) (hKD:K⊆closure D.region) (hKF:∀a∈F,(a:Plane)∉K) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K∩D.region,
      |(solutionEnergy (Z n))⁻¹*((Z n).v x)^(p n+1)|<ε ∧
      |(solutionEnergy (Z n))⁻¹*((Z n).u x)^(q n+1)|<ε := by
  intro ε hε
  have hM1 : 0<M+1 := by linarith
  filter_upwards [finite_superlevel_inverse_energy_sources_decay D hg hconn p q hp hq hpt hqt
    Z hM hu hv F hF hfinite hK hKD hKF (ε/(M+1)) (div_pos hε hM1)] with n hn x hx
  have hbound (w b:ℝ) (hw:0<w) (hwM:w ≤ M)
      (hsmall:|(solutionEnergy (Z n))⁻¹*w^b|<ε/(M+1)) :
      |(solutionEnergy (Z n))⁻¹*w^(b+1)|<ε := by
    rw [Real.rpow_add_one hw.ne',←mul_assoc,abs_mul,abs_of_pos hw]
    have hmul := mul_le_mul_of_nonneg_left hwM (abs_nonneg ((solutionEnergy (Z n))⁻¹*w^b))
    have hmul' := mul_le_mul_of_nonneg_right hsmall.le hM
    have he : (ε/(M+1))*M<ε := by
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hM1).mpr
      nlinarith
    exact hmul.trans_lt (hmul'.trans_lt he)
  exact ⟨hbound _ _ ((Z n).positive_v x hx.2) (hv n x hx.2) (hn x hx).1,
    hbound _ _ ((Z n).positive_u x hx.2) (hu n x hx.2) (hn x hx).2⟩

end PlanarArxiv.Concentration
