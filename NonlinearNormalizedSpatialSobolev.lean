import NonlinearSpatialIncrementSobolev
import NonlinearNormalizedSpatialHessian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A bound on real weak derivatives, not on a postulated jet. -/
def HasActualW22Bound (f : E → ℝ) (Ω : Set E) (D : ℝ) : Prop :=
  ∃v : DeGiorgi.MemW1pWitness 2 f Ω,
    ∃vd : ∀i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => v.weakGrad x i) Ω,
      w22Size v vd ≤ D

private theorem source_w22_of_actual_scalar_jets
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {F profile : ℝ → ℝ} {b w e : E → ℝ} (hF : ContDiff ℝ 3 F)
    {D H M a : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hjet : ∀r≥0,∀n : ℕ,n ≤ 3 → ∀t : ℝ,|t| ≤ H+1 →
      |iteratedDeriv n F (profile r+t)| ≤ D)
    (hbC : ContDiffOn ℝ 2 b Ω) (hwC : ContDiffOn ℝ 2 w Ω)
    (hbe : ∀x∈Ω,b x=profile ‖x‖+e x ∧ |e x| ≤ H)
    (hbase : ∀x∈Ω,‖fderiv ℝ b x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 b x‖ ≤ M)
    (hsmall : ∀x∈Ω,|w x| ≤ a ∧ ‖fderiv ℝ w x‖ ≤ a)
    (hH : MemLp (fun x => iteratedFDeriv ℝ 2 w x) 2 (volume.restrict Ω)) :
    HasActualW22Bound (fun x => F (b x+w x)-F (b x)) Ω
      (D*(4*lpNorm (fun x => iteratedFDeriv ℝ 2 w x) 2 (volume.restrict Ω)+
        a*(4*M^2+16*M+9)*(volume Ω).toReal^(1/2 : ℝ))) := by
  apply nonlinear_increment_w22_bound hΩ hb hF hbC hwC hD hM ha ha1 hbase hsmall
  · intro x hx t ht
    have hs : |e x+t| ≤ H+1 := (abs_add_le _ _).trans (add_le_add (hbe x hx).2 ht)
    have h1 := hjet ‖x‖ (norm_nonneg _) 1 (by omega) (e x+t) hs
    have h2 := hjet ‖x‖ (norm_nonneg _) 2 (by omega) (e x+t) hs
    have h3 := hjet ‖x‖ (norm_nonneg _) 3 le_rfl (e x+t) hs
    constructor
    · simpa only [iteratedDeriv_one,(hbe x hx).1,add_assoc] using h1
    constructor
    · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,(hbe x hx).1,add_assoc] using h2
    · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,(hbe x hx).1,add_assoc] using h3
  · exact hH

/-- Both actual finite-profile nonlinearities give uniformly controlled W22
increments. The scalar derivative hypotheses are discharged using the actual
fixed-order bounded-shift decay theorem on the whole perturbation interval. -/
theorem uniform_normalized_spatial_w22_increment
    {k₀ k₁ m l upper H : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l upper)
    (hk₀ : 0 < k₀) (hm : 2 < m) (hH : 0 ≤ H) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧ ∀p κ s : ℝ,
      P ≤ p → κ∈Icc k₀ k₁ → s∈Icc l upper →
      3 < p ∧ 3 < κ*p ∧ ∀sol : PowerSolution p (κ*p) s,
      ∀Ω : Set E,IsOpen Ω → Bornology.IsBounded Ω →
      ∀bV wV eV bU wU eU : E → ℝ,∀M a : ℝ,
      0 ≤ M → 0 ≤ a → a ≤ 1 →
      ContDiffOn ℝ 2 bV Ω → ContDiffOn ℝ 2 wV Ω →
      ContDiffOn ℝ 2 bU Ω → ContDiffOn ℝ 2 wU Ω →
      (∀x∈Ω,bV x=sol.v ‖x‖+eV x ∧ |eV x| ≤ H) →
      (∀x∈Ω,bU x=sol.u ‖x‖+eU x ∧ |eU x| ≤ H) →
      (∀x∈Ω,‖fderiv ℝ bV x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 bV x‖ ≤ M) →
      (∀x∈Ω,‖fderiv ℝ bU x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 bU x‖ ≤ M) →
      (∀x∈Ω,|wV x| ≤ a ∧ ‖fderiv ℝ wV x‖ ≤ a) →
      (∀x∈Ω,|wU x| ≤ a ∧ ‖fderiv ℝ wU x‖ ≤ a) →
      MemLp (fun x => iteratedFDeriv ℝ 2 wV x) 2 (volume.restrict Ω) →
      MemLp (fun x => iteratedFDeriv ℝ 2 wU x) 2 (volume.restrict Ω) →
      HasActualW22Bound (fun x => powerSource p (bV x+wV x)-powerSource p (bV x)) Ω
        (C*(4*lpNorm (fun x => iteratedFDeriv ℝ 2 wV x) 2 (volume.restrict Ω)+
          a*(4*M^2+16*M+9)*(volume Ω).toReal^(1/2 : ℝ))) ∧
      HasActualW22Bound (fun x => powerSource (κ*p) (bU x+wU x)-powerSource (κ*p) (bU x)) Ω
        (C*(4*lpNorm (fun x => iteratedFDeriv ℝ 2 wU x) 2 (volume.restrict Ω)+
          a*(4*M^2+16*M+9)*(volume Ω).toReal^(1/2 : ℝ))) := by
  obtain ⟨P,C,hP,hC,hbound⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 3 (by linarith : 0 ≤ H+1)
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨_,_,hp3,hq3,hfp,hfq,hdec⟩ := hbound p κ s hp hκ hs
  refine ⟨by simpa using hp3,by simpa using hq3,?_⟩
  intro sol Ω hΩ hb bV wV eV bU wU eU M a hM ha ha1 hbVC hwVC hbUC hwUC hbeV hbeU hbaseV hbaseU hsmallV hsmallU hHV hHU
  have hz : |(0 : ℝ)| ≤ H+1 := by simpa using (show 0 ≤ H+1 by linarith)
  have hK (r : ℝ) (hr : 0 ≤ r) : C*(1+r)^(-m) ≤ C := by
    have hh := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ 1+r)
      (by linarith : -m ≤ 0)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hC.le
  constructor
  · exact source_w22_of_actual_scalar_jets hΩ hb hfp hC.le hM ha ha1
      (fun r hr n hn t ht => ((le_add_of_nonneg_right (abs_nonneg _)).trans
        (hdec sol n hn r hr t 0 ht hz)).trans (hK r hr))
      hbVC hwVC hbeV hbaseV hsmallV hHV
  · exact source_w22_of_actual_scalar_jets hΩ hb hfq hC.le hM ha ha1
      (fun r hr n hn t ht => ((le_add_of_nonneg_left (abs_nonneg _)).trans
        (hdec sol n hn r hr 0 t hz ht)).trans (hK r hr))
      hbUC hwUC hbeU hbaseU hsmallU hHU

end RadialPower.Residual.Spatial
