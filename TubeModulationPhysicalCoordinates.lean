import ConstructedNondegenerateMomentCLM

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped ContDiff
namespace RadialPower.TubeModulation
open ConstructedNondegenerate Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

def physicalCenterScale {N:ℕ} (p:ℝ) (δ:Fin N→ℝ) :
    (Fin N×Fin 2→ℝ)→L[ℝ](Fin N→E) :=
  ContinuousLinearMap.pi (fun i=>(p*δ i) • ((ContinuousLinearMap.proj i).comp
    (nativeConfigurationCoordinates N).toContinuousLinearMap))

def physicalCenterMap {N:ℕ} (p:ℝ) (δ:Fin N→ℝ) (ξ₀:Fin N→E)
    (t:Fin N×Fin 2→ℝ) : Fin N→E := ξ₀+physicalCenterScale p δ t

theorem physicalCenterScale_single {N:ℕ} (p:ℝ) (δ:Fin N→ℝ) (ν:Fin N×Fin 2) :
    physicalCenterScale p δ (Pi.single ν 1)=(p*δ ν.1) • configurationCoordinateDirection ν.1 ν.2 := by
  have hh:=nativeConfigurationCoordinates_single ν
  funext i
  change (p*δ i) • nativeConfigurationCoordinates N (Pi.single ν 1) i=
    (p*δ ν.1) • configurationCoordinateDirection ν.1 ν.2 i
  rw [hh]
  by_cases hi:i=ν.1
  · subst i
    rfl
  · simp only [configurationCoordinateDirection,Pi.single_apply,if_neg hi,smul_zero]

theorem physicalCenterMap_hasFDerivAt {N:ℕ} (p:ℝ) (δ:Fin N→ℝ) (ξ₀:Fin N→E)
    (t:Fin N×Fin 2→ℝ) : HasFDerivAt (physicalCenterMap p δ ξ₀) (physicalCenterScale p δ) t :=
  (physicalCenterScale p δ).hasFDerivAt.const_add ξ₀

theorem physicalCenterMap_zero {N:ℕ} (p:ℝ) (δ:Fin N→ℝ) (ξ₀:Fin N→E) :
    physicalCenterMap p δ ξ₀ 0=ξ₀ := by simp [physicalCenterMap]

/-- Each center displacement retains its own original scale delta_i. -/
theorem physicalCenterMap_component_bound {N:ℕ} {p:ℝ} (hp:0≤p)
    {δ:Fin N→ℝ} (hδ:∀i,0≤δ i) (ξ₀:Fin N→E) (t:Fin N×Fin 2→ℝ) (i:Fin N) :
    ‖physicalCenterMap p δ ξ₀ t i-ξ₀ i‖≤
      ‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*p*δ i*‖t‖ := by
  change ‖(ξ₀ i+(p*δ i) • nativeConfigurationCoordinates N t i)-ξ₀ i‖≤_
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (hδ i))]
  calc
    _ ≤ (p*δ i)*‖nativeConfigurationCoordinates N t‖:=
      mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (mul_nonneg hp (hδ i))
    _ ≤ (p*δ i)*(‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*‖t‖):=
      mul_le_mul_of_nonneg_left ((nativeConfigurationCoordinates N).toContinuousLinearMap.le_opNorm t)
        (mul_nonneg hp (hδ i))
    _ = _:=by ring

theorem physicalCenterMap_norm_bound {N:ℕ} {p D:ℝ} (hp:0≤p) (hD:0≤D)
    {δ:Fin N→ℝ} (hδ:∀i,0≤δ i) (hδD:∀i,δ i≤D)
    (ξ₀:Fin N→E) (t:Fin N×Fin 2→ℝ) :
    ‖physicalCenterMap p δ ξ₀ t-ξ₀‖≤
      ‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*p*D*‖t‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (physicalCenterMap_component_bound hp hδ ξ₀ t i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hδD i) (by positivity)) (norm_nonneg _))

theorem physicalCenterMap_comp_fderiv_single {N:ℕ} {Y:Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p:ℝ) (δ:Fin N→ℝ) (ξ₀:Fin N→E) (F:(Fin N→E)→Y) (t:Fin N×Fin 2→ℝ)
    (hF:DifferentiableAt ℝ F (physicalCenterMap p δ ξ₀ t)) (ν:Fin N×Fin 2) :
    fderiv ℝ (F ∘ physicalCenterMap p δ ξ₀) t (Pi.single ν 1)=
      fderiv ℝ F (physicalCenterMap p δ ξ₀ t)
        ((p*δ ν.1) • configurationCoordinateDirection ν.1 ν.2) := by
  rw [(hF.hasFDerivAt.comp t (physicalCenterMap_hasFDerivAt p δ ξ₀ t)).fderiv]
  change fderiv ℝ F _ (physicalCenterScale p δ (Pi.single ν 1))=_
  rw [physicalCenterScale_single]

end RadialPower.TubeModulation
