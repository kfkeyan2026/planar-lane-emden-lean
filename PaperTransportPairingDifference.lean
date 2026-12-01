import PaperTransportPairingIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE PlanarPDE.NormalizedBoundary
open PlanarPDE.GreenQuotient PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open PlanarPDE.RobinMinimum
open scoped ENNReal Topology
namespace PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane
variable (D : Domain) (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region
variable {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
local notation "r" => ENNReal.ofReal ((p+1)/p)
local notation "s" => ENNReal.ofReal (q+1)
local notation "t" => ENNReal.ofReal ((q+1)/q)

/-- Exact transport identity for the actual C2 Perron operator. Both row
integrability and outer integrability are retained before subtracting. -/
theorem transported_pairing_difference [Fact (1 ≤ r)] [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    [ENNReal.HolderConjugate s t]
    {a b : Plane} (Φ : AreaTransport D.region a b)
    (f : Lp ℝ r μ) (g : Lp ℝ t μ) {v w : Plane→ℝ}
    (hf : (f:Plane→ℝ)=ᵐ[μ] v) (hgg : (g:Plane→ℝ)=ᵐ[μ] w) :
    let fΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain f
    let gΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain g
    realLpPairing μ s t (operator D hg hp hq fΦ) gΦ -
      realLpPairing μ s t (operator D hg hp hq f) g =
    ∫x in D.region,∫y in D.region,
      (Perron.green D hg (Φ.map x) (Φ.map y)-Perron.green D hg x y)*v y*w x := by
  dsimp only
  let fΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain f
  let gΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain g
  have hfΦ : (fΦ:Plane→ℝ)=ᵐ[μ] fun x=>v (Φ.map.symm x) :=
    (Lp.coeFn_compMeasurePreserving f Φ.inverse_preserves_domain).trans
      (Φ.inverse_preserves_domain.quasiMeasurePreserving.ae_eq hf)
  have hgΦ : (gΦ:Plane→ℝ)=ᵐ[μ] fun x=>w (Φ.map.symm x) :=
    (Lp.coeFn_compMeasurePreserving g Φ.inverse_preserves_domain).trans
      (Φ.inverse_preserves_domain.quasiMeasurePreserving.ae_eq hgg)
  obtain ⟨hi,he⟩ := green_pairing_integral D hg hp hq f g hf hgg
  obtain ⟨hiΦ,heΦ⟩ := green_pairing_integral D hg hp hq fΦ gΦ hfΦ hgΦ
  have hinner (x : Plane) :
      (∫y in D.region,Perron.green D hg (Φ.map x) y*v (Φ.map.symm y)*w x)=
      ∫y in D.region,Perron.green D hg (Φ.map x) (Φ.map y)*v y*w x := by
    rw [←Φ.integral_comp_domain (fun y=>Perron.green D hg (Φ.map x) y*v (Φ.map.symm y)*w x)]
    simp only [Φ.map.symm_apply_apply]
  have hiT : Integrable (fun x=>∫y in D.region,
      Perron.green D hg (Φ.map x) (Φ.map y)*v y*w x) μ := by
    apply (Φ.preserves_domain.integrable_comp_of_integrable hiΦ).congr
    apply Eventually.of_forall
    intro x
    simpa only [Function.comp_apply,Φ.map.symm_apply_apply] using hinner x
  have heT : realLpPairing μ s t (operator D hg hp hq fΦ) gΦ=
      ∫x in D.region,∫y in D.region,
      Perron.green D hg (Φ.map x) (Φ.map y)*v y*w x := by
    rw [heΦ,←Φ.integral_comp_domain (fun x=>∫y in D.region,
      Perron.green D hg x y*v (Φ.map.symm y)*w (Φ.map.symm x))]
    simp only [Φ.map.symm_apply_apply]
    exact integral_congr_ae (.of_forall hinner)
  rw [heT,he,←integral_sub hiT hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  have hrow := (green_row_integrable D hg hp f hf hx).mul_const (w x)
  have hrowΦ := (green_row_integrable D hg hp fΦ hfΦ (Φ.mapsTo hx)).mul_const (w x)
  have hrowT : Integrable (fun y=>Perron.green D hg (Φ.map x) (Φ.map y)*v y*w x) μ := by
    simpa only [Function.comp_def,Φ.map.symm_apply_apply] using
      Φ.preserves_domain.integrable_comp_of_integrable hrowΦ
  rw [←integral_sub hrowT hrow]
  exact integral_congr_ae (.of_forall fun y=>by ring)

end PlanarArxiv.GreenOperator
