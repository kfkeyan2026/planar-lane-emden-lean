import SignedGreenClassicalWitness
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
open ProjectionBoundaryRegularity ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [SecondCountableTopology F]

def closureExtend {Ω : Set E} (f : C(closure Ω,F)) (x : E) : F :=
  by classical exact if hx : x∈closure Ω then f ⟨x,hx⟩ else 0

omit [NormedSpace ℝ F] [SecondCountableTopology F] in
theorem closureExtend_continuousOn {Ω : Set E} (f : C(closure Ω,F)) :
    ContinuousOn (closureExtend f) (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  funext x
  simp [closureExtend,x.property]

def closureToL2 {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    [CompactSpace (closure Ω)] : C(closure Ω,F) →L[ℝ] Lp F 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun f=>(continuousOn_closure_memLp hΩ hb (closureExtend_continuousOn f)).toLp
        (closureExtend f)
      map_add' := by
        intro f g
        have he : closureExtend (f+g)=closureExtend f+closureExtend g := by
          funext x
          simp only [closureExtend]
          split <;> simp_all [closureExtend]
        simp only [he]
        exact MemLp.toLp_add _ _
      map_smul' := by
        intro c f
        have he : closureExtend (c • f)=c • closureExtend f := by
          funext x
          simp only [closureExtend]
          split <;> simp_all [closureExtend]
        simp only [he,RingHom.id_apply]
        exact MemLp.toLp_const_smul _ _ }

    (l2Size Ω (fun _ : E=>(1:ℝ))) (by
      intro f
      change ‖(continuousOn_closure_memLp hΩ hb (closureExtend_continuousOn f)).toLp (closureExtend f)‖≤_
      rw [Lp.norm_toLp]
      change l2Size Ω (closureExtend f)≤l2Size Ω (fun _ : E=>(1:ℝ))*‖f‖
      rw [mul_comm]
      apply l2Size_le_mul (continuousOn_closure_memLp hΩ hb (closureExtend_continuousOn f))
        (continuous_memLp_two_bounded hΩ hb continuous_const)
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      simpa [closureExtend,subset_closure hx] using f.norm_coe_le_norm ⟨x,subset_closure hx⟩)

theorem closureToL2_eq_toLp {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    [CompactSpace (closure Ω)] (f : C(closure Ω,F)) {g : E → F}
    (hg : MemLp g 2 (volume.restrict Ω))
    (he : ∀x (hx : x∈Ω),g x=f ⟨x,subset_closure hx⟩) :
    closureToL2 hΩ hb f=hg.toLp g := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (continuousOn_closure_memLp hΩ hb
      (closureExtend_continuousOn f)),hg.coeFn_toLp,ae_restrict_mem hΩ.measurableSet]
    with x hf hg hx
  change _= _ at hf
  rw [show (closureToL2 hΩ hb f) x=closureExtend f x from hf,hg]
  simpa [closureExtend,subset_closure hx] using (he x hx).symm

end RadialPower.SignedGreen

