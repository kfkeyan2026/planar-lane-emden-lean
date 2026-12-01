import AnnulusNonuniquenessDomain
import AnnulusNonuniquenessOrbit
import AnnulusNonuniquenessHalfTurn

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.AnnulusNonuniqueness
open LeastEnergy
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

local instance domainClosureCompact (D : Domain) : CompactSpace (closure D.region) :=
  isCompact_iff_compactSpace.mp D.compact

/-- The two actual continuous fields, keeping the original closure. -/
def closedPair {D : Domain} {p q : ℝ} (Z : Solution D p q) :
    C(closure D.region,ℝ)×C(closure D.region,ℝ) :=
  (⟨fun x=>Z.u x,Z.continuous_u.comp_continuous continuous_subtype_val Subtype.property⟩,
   ⟨fun x=>Z.v x,Z.continuous_v.comp_continuous continuous_subtype_val Subtype.property⟩)

def solutionSumDistance {D : Domain} {p q : ℝ} (Z W : Solution D p q) : ℝ :=
  ‖(closedPair Z).1-(closedPair W).1‖+‖(closedPair Z).2-(closedPair W).2‖

def HalfTurnFixed {D : Domain} {p q : ℝ} (Z : Solution D p q) : Prop :=
  EqOn (fun x=>(Z.u (-x),Z.v (-x))) (fun x=>(Z.u x,Z.v x)) (closure D.region)

variable {D : Domain} (hrot : ∀θ x,x∈D.region ↔ planeRotation θ x∈D.region)
include hrot

def rotated {p q : ℝ} (Z : Solution D p q) (θ : ℝ) : Solution D p q :=
  pullback (planeRotation θ) (hrot θ) Z

theorem closedPair_rotated {p q : ℝ} (Z : Solution D p q) (θ : ℝ) :
    closedPair (rotated hrot Z θ)=
      (rotationOrbit D hrot Z.u Z.continuous_u θ,rotationOrbit D hrot Z.v Z.continuous_v θ) := rfl

theorem rotated_not_half_turn {p q : ℝ} (Z : Solution D p q)
    (hZ : ¬HalfTurnFixed Z) (θ : ℝ) : ¬HalfTurnFixed (rotated hrot Z θ) := by
  intro hW
  apply hZ
  intro x hx
  have hh := hW (symmetry_closure_maps (planeRotation (-θ)) (hrot (-θ)) hx)
  change (Z.u (planeRotation θ (-planeRotation (-θ) x)),
      Z.v (planeRotation θ (-planeRotation (-θ) x))) =
    (Z.u (planeRotation θ (planeRotation (-θ) x)),Z.v (planeRotation θ (planeRotation (-θ) x))) at hh
  have he : planeRotation θ (planeRotation (-θ) x)=x := by
    rw [←planeRotation_add,add_neg_cancel,planeRotation_zero]
  simpa only [map_neg,he] using hh

theorem distinct_nearby_rotated_solution
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 1<p) (hq : 1<q) (Z : Solution D p q)
    (hZ : IsLeastEnergy Z) (hh : ¬HalfTurnFixed Z) {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    ∃θ : ℝ,|θ|<η ∧ IsLeastEnergy (rotated hrot Z θ) ∧
      closedPair (rotated hrot Z θ)≠closedPair Z ∧ solutionSumDistance (rotated hrot Z θ) Z<ε := by
  obtain ⟨θ,hθ,hdiff,hclose⟩ := small_rotation_sum_close D hrot Z.u Z.v
    Z.continuous_u Z.continuous_v hh hε hη
  refine ⟨θ,hθ,pullback_least_energy (planeRotation θ) (hrot θ) hg hp hq Z hZ,?_,?_⟩
  · intro he
    apply hdiff
    intro x hx
    exact congrArg (fun F : C(closure D.region,ℝ)×C(closure D.region,ℝ)=>
      (F.1 ⟨x,hx⟩,F.2 ⟨x,hx⟩)) he
  · have hU : rotationOrbit D hrot Z.u Z.continuous_u 0=(closedPair Z).1 := by
      ext x; simp only [rotationOrbit,ContinuousMap.coe_mk,planeRotation_zero,closedPair]
    have hV : rotationOrbit D hrot Z.v Z.continuous_v 0=(closedPair Z).2 := by
      ext x; simp only [rotationOrbit,ContinuousMap.coe_mk,planeRotation_zero,closedPair]
    rw [hU,hV] at hclose
    exact hclose

/-- The full orbit is infinite, and every orbit member has different positive
least-energy solutions arbitrarily close in the original sum norm. -/
theorem entire_rotation_orbit_nonisolated
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 1<p) (hq : 1<q) (Z : Solution D p q)
    (hZ : IsLeastEnergy Z) (hh : ¬HalfTurnFixed Z) :
    (range (fun θ=>closedPair (rotated hrot Z θ))).Infinite ∧
    (∀θ : ℝ,IsLeastEnergy (rotated hrot Z θ)) ∧
    ∀θ ε : ℝ,0<ε → ∃W : Solution D p q,IsLeastEnergy W ∧
      closedPair W≠closedPair (rotated hrot Z θ) ∧ solutionSumDistance W (rotated hrot Z θ)<ε := by
  refine ⟨?_,?_,?_⟩
  · simpa only [closedPair_rotated] using rotation_orbit_infinite D hrot Z.u Z.v Z.continuous_u Z.continuous_v hh
  · intro θ
    exact pullback_least_energy (planeRotation θ) (hrot θ) hg hp hq Z hZ
  · intro θ ε hε
    have hleast := pullback_least_energy (planeRotation θ) (hrot θ) hg hp hq Z hZ
    obtain ⟨φ,_hφ,hW,hd,hc⟩ := distinct_nearby_rotated_solution hrot hg hp hq
      (rotated hrot Z θ) hleast (rotated_not_half_turn hrot Z hh θ) hε (by norm_num : (0:ℝ)<1)
    exact ⟨rotated hrot (rotated hrot Z θ) φ,hW,hd,hc⟩

omit hrot in
/-- Literal annuli supply the smooth connected geometry and all rotation
symmetries internally; the arbitrary real exponent path is only eventually large. -/
theorem actual_annulus_eventual_nonuniqueness {a b : ℝ} (ha : 0<a) (hab : a<b)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution (annulusDomain a b ha hab) (p n) (q n))
    (hZ : ∀n,IsLeastEnergy (Z n)) :
    ∀ᶠn in atTop,
      (range (fun θ=>closedPair (rotated (annulus_rotation a b) (Z n) θ))).Infinite ∧
      (∀θ : ℝ,IsLeastEnergy (rotated (annulus_rotation a b) (Z n) θ)) ∧
      ∀θ ε : ℝ,0<ε → ∃W : Solution (annulusDomain a b ha hab) (p n) (q n),IsLeastEnergy W ∧
        closedPair W≠closedPair (rotated (annulus_rotation a b) (Z n) θ) ∧
        solutionSumDistance W (rotated (annulus_rotation a b) (Z n) θ)<ε := by
  have hh := least_energy_eventually_not_half_turn (annulusDomain a b ha hab)
    (annulus_C4_graph ha hab) (annulus_preconnected ha) (by
      intro h; change a<‖(0:Plane)‖ ∧ _ at h; simpa using (ha.trans h.1))
    (annulus_rotation a b Real.pi) p q hpt hqt Z hZ
  filter_upwards [hh,hpt.eventually (eventually_gt_atTop 1),hqt.eventually (eventually_gt_atTop 1)] with n hn hp hq
  exact entire_rotation_orbit_nonisolated (annulus_rotation a b) (annulus_C4_graph ha hab)
    hp hq (Z n) (hZ n) hn

end PlanarPDE.AnnulusNonuniqueness
