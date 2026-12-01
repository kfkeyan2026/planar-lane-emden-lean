import PaperIdentificationSourcePotential
import PaperLogPairNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Extend the actual errors by their integral right-hand sides. Since
the two coefficients vanish outside the same core, the extension solves
the integral system on the entire plane without imposing boundary data. -/
theorem core_integral_extension (S:Set Plane)
    (c₁ c₂ a b h₁ h₂ τ₁ τ₂:Plane→ℝ)
    (hc₁:∀z∉S,c₁ z=0) (hc₂:∀z∉S,c₂ z=0)
    (ha:∀y∈S,a y=bridgePotential (fun z=>c₁ z*b z) y+h₁ y+bridgePotential τ₁ y)
    (hb:∀y∈S,b y=bridgePotential (fun z=>c₂ z*a z) y+h₂ y+bridgePotential τ₂ y) :
    ∃w₁ w₂:Plane→ℝ,EqOn w₁ a S ∧ EqOn w₂ b S ∧
      (∀y,w₁ y=bridgePotential (fun z=>c₁ z*w₂ z) y+h₁ y+bridgePotential τ₁ y) ∧
      (∀y,w₂ y=bridgePotential (fun z=>c₂ z*w₁ z) y+h₂ y+bridgePotential τ₂ y) ∧
      (∀y,w₁ y=bridgePotential (fun z=>c₁ z*b z) y+h₁ y+bridgePotential τ₁ y) ∧
      (∀y,w₂ y=bridgePotential (fun z=>c₂ z*a z) y+h₂ y+bridgePotential τ₂ y) := by
  let w₁:=fun y=>bridgePotential (fun z=>c₁ z*b z) y+h₁ y+bridgePotential τ₁ y
  let w₂:=fun y=>bridgePotential (fun z=>c₂ z*a z) y+h₂ y+bridgePotential τ₂ y
  have he₁:EqOn w₁ a S:=fun y hy=>(ha y hy).symm
  have he₂:EqOn w₂ b S:=fun y hy=>(hb y hy).symm
  have hs₁:(fun z=>c₁ z*w₂ z)=(fun z=>c₁ z*b z) := by
    funext z
    by_cases hz:z∈S
    · rw [he₂ hz]
    · rw [hc₁ z hz,zero_mul,zero_mul]
  have hs₂:(fun z=>c₂ z*w₁ z)=(fun z=>c₂ z*a z) := by
    funext z
    by_cases hz:z∈S
    · rw [he₁ hz]
    · rw [hc₂ z hz,zero_mul,zero_mul]
  exact ⟨w₁,w₂,he₁,he₂,fun y=>by rw [hs₁],fun y=>by rw [hs₂],
    fun _=>rfl,fun _=>rfl⟩

theorem inLogPairSpace_of_point_bound {u v:Plane→ℝ} {C:ℝ}
    (hu:Continuous u) (hv:Continuous v) (hb:∀y,|u y|+|v y|≤C*ell y) :
    InLogPairSpace u v ∧ logPairNorm u v≤C := by
  have hbound:BddAbove (logPairRange u v) := by
    refine ⟨C,?_⟩
    rintro _ ⟨y,rfl⟩
    exact (div_le_iff₀ (zero_lt_one.trans_le (one_le_ell y))).mpr (hb y)
  refine ⟨⟨hu,hv,hbound⟩,csSup_le (range_nonempty _) ?_⟩
  rintro _ ⟨y,rfl⟩
  exact (div_le_iff₀ (zero_lt_one.trans_le (one_le_ell y))).mpr (hb y)

/-- Removing the physical error before applying the inverse replaces it
by its compact-potential image. The latter has the small weighted bound. -/
theorem subtract_physical_integral_error (c w h τ:Plane→ℝ)
    (he:∀y,w y=bridgePotential (fun z=>c z*w z) y+h y+bridgePotential τ y)
    (hiw:∀y,Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*(c z*w z)))
    (hih:∀y,Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*(c z*h z))) :
    ∀y,w y-h y=bridgePotential (fun z=>c z*(w z-h z)) y+
      (bridgePotential (fun z=>c z*h z) y+bridgePotential τ y) := by
  intro y
  have hf:(fun z=>c z*(w z-h z))=(fun z=>c z*w z-c z*h z):=by funext z; ring
  rw [hf,bridgePotential_sub_source _ _ y (hiw y) (hih y),he y]
  ring

/-- The cross-system version uses the opposite component in each true
source; no componentwise scalar self-interaction is introduced. -/
theorem subtract_physical_cross_error (c₁ c₂ w₁ w₂ h₁ h₂ τ₁ τ₂:Plane→ℝ)
    (he₁:∀y,w₁ y=bridgePotential (fun z=>c₁ z*w₂ z) y+h₁ y+bridgePotential τ₁ y)
    (he₂:∀y,w₂ y=bridgePotential (fun z=>c₂ z*w₁ z) y+h₂ y+bridgePotential τ₂ y)
    (hiw₁:∀y,Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*(c₁ z*w₂ z)))
    (hiw₂:∀y,Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*(c₂ z*w₁ z)))
    (hih₁:∀y,Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*(c₁ z*h₂ z)))
    (hih₂:∀y,Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*(c₂ z*h₁ z))) :
    (∀y,w₁ y-h₁ y=bridgePotential (fun z=>c₁ z*(w₂ z-h₂ z)) y+
      (bridgePotential (fun z=>c₁ z*h₂ z) y+bridgePotential τ₁ y)) ∧
    (∀y,w₂ y-h₂ y=bridgePotential (fun z=>c₂ z*(w₁ z-h₁ z)) y+
      (bridgePotential (fun z=>c₂ z*h₁ z) y+bridgePotential τ₂ y)) := by
  constructor
  · intro y
    have hf:(fun z=>c₁ z*(w₂ z-h₂ z))=(fun z=>c₁ z*w₂ z-c₁ z*h₂ z):=by funext z; ring
    rw [hf,bridgePotential_sub_source _ _ y (hiw₁ y) (hih₁ y),he₁ y]
    ring
  · intro y
    have hf:(fun z=>c₂ z*(w₁ z-h₁ z))=(fun z=>c₂ z*w₁ z-c₂ z*h₁ z):=by funext z; ring
    rw [hf,bridgePotential_sub_source _ _ y (hiw₂ y) (hih₂ y),he₂ y]
    ring

end PlanarArxiv.Multicore
