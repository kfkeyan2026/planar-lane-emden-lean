import PaperTheorem18GroundState
import PaperGroundStateShiftedInverse

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy
open ProjectedSchur PaperRelativeIndex RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane

/-- The physical shifted Dirichlet inverse evaluated at the source ds. -/
def shiftedField (D:Domain) {p q:ℝ} (Z:Solution D p q) (hp:2≤p) (hq:2≤q)
    (s:Energy D.isOpen):E→ℝ:=
  valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    (Ring.inverse (1+(1/2:ℝ) • (weightV D Z hp+weightU D Z hq))
      (((1/2:ℝ) • (weightU D Z hq-weightV D Z hp)) s))

/-- The original integral Q, on the full actual H01 energy space. -/
def physicalQ (D:Domain) {p q:ℝ} (Z:Solution D p q) (hp:2≤p) (hq:2≤q)
    (s:Energy D.isOpen):ℝ:=
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  ‖s‖^2-(∫x in D.region,((q*(Z.u x)^(q-1)+p*(Z.v x)^(p-1))/2)*(j s x)^2)+
    (∫x in D.region,((q*(Z.u x)^(q-1)-p*(Z.v x)^(p-1))/2)*shiftedField D Z hp hq s x*j s x)

theorem physicalQ_eq_schur (D:Domain) {p q:ℝ} (Z:Solution D p q)
    (hp:2≤p) (hq:2≤q) (s:Energy D.isOpen):
    physicalQ D Z hp hq s=inner ℝ (groundStateSchur D Z hp hq s) s:=
  (schur_physical_integral D Z hp hq s).symm

/-- Part (i) of Theorem 1.8, expressed directly in the physical integral
Q and the original classical nondegeneracy condition. The shifted field
is simultaneously certified as the unique actual H01 weak solution. -/
theorem actual_least_energy_relative_index (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℝ} (hp:2≤p) (hq:2≤q)
    (Z:Solution D p q) (hZ:IsLeastEnergy Z):
    IsGreatest (negativeDimensions (physicalQ D Z hp hq)) 1 ∧
    (ClassicalNondegenerate D Z→∀basis:HilbertBasis ℕ ℝ (Energy D.isOpen),
      ∀ᶠn in atTop,IsGreatest (negativeDimensions
        (fun z:PublicHilbertExhaustion.U basis n×PublicHilbertExhaustion.U basis n=>
          physicalHessian (weightV D Z hp) (weightU D Z hq) (z.1,z.2))) (n+1)) ∧
    (∀s:Energy D.isOpen,
      let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
      let rhs:=fun w:E→ℝ=>fun x=>((q*(Z.u x)^(q-1)-p*(Z.v x)^(p-1))/2)*j s x-
        ((q*(Z.u x)^(q-1)+p*(Z.v x)^(p-1))/2)*w x
      IsH01Poisson D.region (rhs (shiftedField D Z hp hq s)) (shiftedField D Z hp hq s) ∧
        ∀w:E→ℝ,IsH01Poisson D.region (rhs w) w→
          w=ᵐ[volume.restrict D.region]shiftedField D Z hp hq s):=by
  obtain ⟨hi,hr⟩:=theorem_1_8_i D hg hconn hp hq Z hZ
  refine ⟨?_,hr,?_⟩
  · have he:physicalQ D Z hp hq=fun s=>inner ℝ (groundStateSchur D Z hp hq s) s:=
      funext (physicalQ_eq_schur D Z hp hq)
    rwa[he]
  · intro s
    exact ⟨schur_shifted_poisson D Z hp hq s,fun w hw=>shifted_poisson_unique D Z hp hq s w hw⟩

end PlanarArxiv.GroundStateEnergy
