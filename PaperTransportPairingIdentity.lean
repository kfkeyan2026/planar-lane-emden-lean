import PaperTransportSources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE PlanarPDE.NormalizedBoundary
open PlanarPDE.GreenQuotient PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open scoped ENNReal Topology
namespace PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane
variable (D : Domain) (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region
variable {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
local notation "r" => ENNReal.ofReal ((p+1)/p)
local notation "s" => ENNReal.ofReal (q+1)
local notation "t" => ENNReal.ofReal ((q+1)/q)

/-- Removing the diagonal convention from the measurable Perron kernel is
an almost-everywhere identity on every actual row. -/
theorem kernel_row_eq_green (x : Plane) (hx : x∈D.region) :
    (fun y => K D hg (x,y)) =ᵐ[μ] Perron.green D hg x := by
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
    (show ∀ᵐ y ∂μ, y≠x from ae_iff.mpr (by simp))] with y hy hne
  exact indicator_of_mem (show (x,y)∈offDiagonal D from ⟨hx,hy,Ne.symm hne⟩) _

include hp in
theorem green_row_integrable (f : Lp ℝ r μ) {v : Plane→ℝ}
    (hf : (f:Plane→ℝ)=ᵐ[μ] v) {x : Plane} (hx : x∈D.region) :
    Integrable (fun y => Perron.green D hg x y*v y) μ := by
  apply ((potential_estimate D hg hp (Lp.stronglyMeasurable f).measurable
    (Lp.memLp f) hx).1).congr
  filter_upwards [kernel_row_eq_green D hg x hx,hf] with y hy hz
  exact congrArg₂ (·*·) hy hz

/-- The actual complete-Lp pairing equals the literal iterated Perron
Green integral, with integrability of that outer integral proved. -/
theorem green_pairing_integral [Fact (1 ≤ r)] [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    [ENNReal.HolderConjugate s t]
    (f : Lp ℝ r μ) (g : Lp ℝ t μ) {v w : Plane→ℝ}
    (hf : (f:Plane→ℝ)=ᵐ[μ] v) (hgg : (g:Plane→ℝ)=ᵐ[μ] w) :
    Integrable (fun x => ∫y in D.region, Perron.green D hg x y*v y*w x) μ ∧
    realLpPairing μ s t (operator D hg hp hq f) g =
      ∫x in D.region,∫y in D.region,Perron.green D hg x y*v y*w x := by
  have he : (fun x => (operator D hg hp hq f) x*g x) =ᵐ[μ]
      fun x => ∫y in D.region,Perron.green D hg x y*v y*w x := by
    filter_upwards [operator_ae D hg hp hq f,hgg,
      ae_restrict_mem D.isOpen.measurableSet] with x hx hw hxΩ
    rw [hx,hw]
    unfold potential
    rw [←integral_mul_const]
    apply integral_congr_ae
    filter_upwards [kernel_row_eq_green D hg x hxΩ,hf] with y hy hz
    exact congrArg (·*w x) (congrArg₂ (·*·) hy hz)
  refine ⟨((Lp.memLp (operator D hg hp hq f)).integrable_mul (Lp.memLp g)).congr he,?_⟩
  rw [realLpPairing_apply]
  exact integral_congr_ae he

end PlanarArxiv.GreenOperator
