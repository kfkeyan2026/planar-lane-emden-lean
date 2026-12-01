import PaperMorseLiouvilleSpectrum
import PaperMorseWeightedOrthogonality

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open RadialShooting MorseSphere
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual Liouville weight has finite, strictly positive planar mass.
Only its positivity is needed for the orthogonality count. -/
theorem scalar_bubble_integrable_positive :
    Integrable (fun x:E=>Real.exp (equalProfile ‖x‖)) ∧
      0<∫x:E,Real.exp (equalProfile ‖x‖) := by
  let r:ℝ:=Real.sqrt 8
  have hr:0<r:=Real.sqrt_pos.mpr (by norm_num)
  have hi:Integrable (fun x:E=>r^2*Real.exp (equalProfile ‖r • x‖)):=by
    have he:(fun x:E=>r^2*Real.exp (equalProfile ‖r • x‖))=fun x=>2*stereoDensity x:=
      funext physical_bubble_stereo_factor
    rw [he]
    exact stereoDensity_integrable.const_mul 2
  have hic:Integrable (fun x:E=>Real.exp (equalProfile ‖r • x‖)):=by
    have hh:=hi.const_mul (r^2)⁻¹
    convert! hh using 1
    funext x
    field_simp [hr.ne']
  have hI:Integrable (fun x:E=>Real.exp (equalProfile ‖x‖)):=
    (integrable_comp_smul_iff (volume:Measure E) _ hr.ne').mp hic
  exact ⟨hI,integral_exp_pos hI⟩

/-- A family of nonzero constant core limits inheriting actual weighted
orthogonality has at most as many vectors as physical cores. -/
theorem constant_core_orthogonality_card_le {d N:ℕ}
    (c:Fin d→Fin N→ℝ) (hc:∀i,∃a,c i a≠0)
    (horth:∀i j,i≠j→
      (∑a,∫y:E,Real.exp (equalProfile ‖y‖)*(c i a*c j a))=0) : d≤N := by
  let v:Fin d→EuclideanSpace ℝ (Fin N):=fun i=>WithLp.toLp 2 (c i)
  apply orthogonal_core_vectors_card_le v
  · intro i hi
    obtain ⟨a,ha⟩:=hc i
    apply ha
    have hh:=congrArg (fun z:EuclideanSpace ℝ (Fin N)=>z a) hi
    simpa only [v,PiLp.toLp_apply,PiLp.zero_apply] using hh
  · intro i j hij
    have hh:=horth i j hij
    simp only [integral_mul_const] at hh
    rw [←Finset.mul_sum] at hh
    have hz:(∑a,c i a*c j a)=0:=
      (mul_eq_zero.mp hh).resolve_left scalar_bubble_integrable_positive.2.ne'
    simpa only [v,PiLp.inner_apply,PiLp.toLp_apply,RCLike.inner_apply,
      RCLike.conj_to_real,mul_comm] using hz

end PlanarArxiv.GroundStateEnergy
