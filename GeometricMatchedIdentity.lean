import GeometricFiniteSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace RadialPower.Geometric
open Matching ProjectionCell MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def matchedProfile (p κ t : ℝ) (hp : 1<p) (hq : 1<κ*p) :
    PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p) :=
  globalPowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p) hp hq

def matchedProjectionU {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU : Fin n→Plane→ℝ)
    (i : Fin n) (x : Plane) : ℝ :=
  projectionLeadingU (matchedProfile p κ (z i).2 hp hq) (z i).1 (ξ i)
    (fun y=>regularPartJoint hΩ hΩb hgraph (y,ξ i)) x-RU i x

def matchedProjectionV {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RV : Fin n→Plane→ℝ)
    (i : Fin n) (x : Plane) : ℝ :=
  projectionLeadingV (matchedProfile p κ (z i).2 hp hq) (z i).1 (ξ i)
    (fun y=>regularPartJoint hΩ hΩb hgraph (y,ξ i)) x-RV i x

def matchedCellU {n : ℕ} (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (i : Fin n) (x : Plane) : ℝ :=
  let L:=p*concentrationRate κ+(z i).1
  (amplitudeU p (κ*p) L/(κ*p))*
    ((κ*p)+(matchedProfile p κ (z i).2 hp hq).u ((Real.exp (-L))⁻¹*‖x-ξ i‖))

def matchedCellV {n : ℕ} (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (i : Fin n) (x : Plane) : ℝ :=
  let L:=p*concentrationRate κ+(z i).1
  (amplitudeV p (κ*p) L/p)*
    (p+(matchedProfile p κ (z i).2 hp hq).v ((Real.exp (-L))⁻¹*‖x-ξ i‖))

def localRemainderU {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU : Fin n→Plane→ℝ)
    (i : Fin n) (x : Plane) : ℝ :=
  -RU i x+∑j∈Finset.univ.erase i,
    (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x-
      (2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1)*
        massA (matchedProfile p κ (z j).2 hp hq)/(κ*p))*canonicalGreen hΩ hΩb hgraph (x,ξ j))

def localRemainderV {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RV : Fin n→Plane→ℝ)
    (i : Fin n) (x : Plane) : ℝ :=
  -RV i x+∑j∈Finset.univ.erase i,
    (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x-
      (2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1)*
        massB (matchedProfile p κ (z j).2 hp hq)/p)*canonicalGreen hΩ hΩb hgraph (x,ξ j))

/-- Exact local formula for the same literal projected bubbles used by 2.14,
with the actual finite matching equation. It holds at every spatial point. -/
theorem actual_matched_sum_identity {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→Plane→ℝ)
    (hm : matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
      (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ z=0)
    (i : Fin n) (x : Plane) :
    (∑j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)=
      matchedCellU p κ hp hq ξ z i x+
        (amplitudeU p (κ*p) (p*concentrationRate κ+(z i).1)/(κ*p))*
          actualErrorU hΩ hΩb hgraph p κ ξ z i x+
        localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x ∧
    (∑j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)=
      matchedCellV p κ hp hq ξ z i x+
        (amplitudeV p (κ*p) (p*concentrationRate κ+(z i).1)/p)*
          actualErrorV hΩ hΩb hgraph p κ ξ z i x+
        localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x := by
  have hc (j:Fin n) : shiftedCoefficient p κ (z j).2=
      ((massA (matchedProfile p κ (z j).2 hp hq),massB (matchedProfile p κ (z j).2 hp hq)),
      (tailC (matchedProfile p κ (z j).2 hp hq),tailD (matchedProfile p κ (z j).2 hp hq))) :=
    shiftedCoefficient_eq_actual p κ (z j).2 hp hq
  have hmu := congrArg (fun f:Fin n→ℝ×ℝ=>(f i).1) hm
  have hmv := congrArg (fun f:Fin n→ℝ×ℝ=>(f i).2) hm
  simp only [matchingSystem,hc,Pi.zero_apply] at hmu hmv
  constructor
  · have he := matched_sum_identity i (κ*p)
      (fun j=>amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1))
      (fun j=>massA (matchedProfile p κ (z j).2 hp hq))
      (fun j=>tailC (matchedProfile p κ (z j).2 hp hq))
      (fun j=>p*concentrationRate κ+(z j).1)
      (fun j=>(matchedProfile p κ (z j).2 hp hq).u
        ((Real.exp (-(p*concentrationRate κ+(z j).1)))⁻¹*‖x-ξ j‖))
      (fun j=>regularPartJoint hΩ hΩb hgraph (x,ξ j))
      (fun j=>canonicalRobin hΩ hΩb hgraph (ξ j))
      (fun j=>canonicalGreen hΩ hΩb hgraph (ξ i,ξ j))
      (fun j=>canonicalGreen hΩ hΩb hgraph (x,ξ j))
      (fun j=>RU j x) (Real.exp_ne_zero _) hmu
    simpa only [matchedProjectionU,projectionLeadingU,matchedCellU,
      actualErrorU,geometricError,localRemainderU,hc] using he
  · have he := matched_sum_identity i p
      (fun j=>amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1))
      (fun j=>massB (matchedProfile p κ (z j).2 hp hq))
      (fun j=>tailD (matchedProfile p κ (z j).2 hp hq))
      (fun j=>p*concentrationRate κ+(z j).1)
      (fun j=>(matchedProfile p κ (z j).2 hp hq).v
        ((Real.exp (-(p*concentrationRate κ+(z j).1)))⁻¹*‖x-ξ j‖))
      (fun j=>regularPartJoint hΩ hΩb hgraph (x,ξ j))
      (fun j=>canonicalRobin hΩ hΩb hgraph (ξ j))
      (fun j=>canonicalGreen hΩ hΩb hgraph (ξ i,ξ j))
      (fun j=>canonicalGreen hΩ hΩb hgraph (x,ξ j))
      (fun j=>RV j x) (Real.exp_ne_zero _) hmv
    simpa only [matchedProjectionV,projectionLeadingV,matchedCellV,
      actualErrorV,geometricError,localRemainderV,hc] using he

end RadialPower.Geometric

