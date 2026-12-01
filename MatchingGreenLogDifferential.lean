import MatchingGreenCanonicalLifting
import MatchingGreenParameterDifferential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem localLogPoleDerivative_contDiff (ξ₀ : V) {d : ℝ} (hd : 0 < d)
    {ξ : V} (hξ : ξ ∈ ball ξ₀ (d/8)) (h : V) (n : ℕ) :
    ContDiff ℝ n (fun x => fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x) (h,0)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hF : ContDiffAt ℝ (n+1 : ℕ) (localLogLifting ξ₀ d hd) (ξ,x) :=
    by exact_mod_cast localLogLifting_contDiffAt ξ₀ hd (z := (ξ,x)) hξ ((n+1 : ℕ) : ℕ∞)
  have hD : ContDiffAt ℝ n (fderiv ℝ (localLogLifting ξ₀ d hd)) (ξ,x) :=
    hF.fderiv_right (by simp)
  exact (hD.comp x (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

/-- The candidate directional data are the actual pole derivative of the
joint logarithmic lifting, with genuine C4 spatial regularity. -/
def localLogPoleDifferential (ξ₀ : V) {d : ℝ} (hd : 0 < d)
    (ξ : V) (hξ : ξ ∈ ball ξ₀ (d/8)) : V →ₗ[ℝ] liftingData where
  toFun h := ⟨fun x => fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x) (h,0),
    localLogPoleDerivative_contDiff ξ₀ hd hξ h 4⟩
  map_add' a b := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x) (a+b,0) =
      fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x) (a,0)+
        fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x) (b,0)
    have he : (a+b,(0 : V))=(a,0)+(b,0) := by simp
    rw [he,map_add]
  map_smul' a h := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x) (a • h,0) =
      a • fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x) (h,0)
    have he : (a • h,(0 : V))=a • (h,0) := by simp
    rw [he,map_smul]

/-- A total data family used only on its genuine open pole neighborhood. -/
def localLogDataFamily (ξ₀ : V) {d : ℝ} (hd : 0 < d) (ξ : V) : liftingData := by
  classical
  exact if hξ : ξ ∈ ball ξ₀ (d/8) then
    ⟨fun x => localLogLifting ξ₀ d hd (ξ,x),localLogLifting_slice_contDiff ξ₀ hd hξ 4⟩
  else 0

theorem localLogDataFamily_apply (ξ₀ : V) {d : ℝ} (hd : 0 < d)
    {ξ : V} (hξ : ξ ∈ ball ξ₀ (d/8)) (x : V) :
    (localLogDataFamily ξ₀ hd ξ : V → ℝ) x=localLogLifting ξ₀ d hd (ξ,x) := by
  simp [localLogDataFamily,hξ]

end RadialPower.MatchingGreen
