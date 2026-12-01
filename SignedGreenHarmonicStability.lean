import ProjectionWeakAlgebra
import ProjectionH01PoincareNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open RadialPower.ProjectionWeak RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual Sobolev subtraction, retaining the literal difference gradient. -/
def differenceWitness {Ω : Set E} {u v : E → ℝ}
    (wu : DeGiorgi.MemW1pWitness 2 u Ω) (wv : DeGiorgi.MemW1pWitness 2 v Ω) :
    DeGiorgi.MemW1pWitness 2 (fun x=>u x-v x) Ω := by
  let w := wu.add (wv.smul (-1))
  exact {
    memLp := wu.memLp.sub wv.memLp
    weakGrad := fun x=>wu.weakGrad x-wv.weakGrad x
    weakGrad_component_memLp := fun i=>(wu.weakGrad_component_memLp i).sub
      (wv.weakGrad_component_memLp i)
    isWeakGrad := by simpa only [w,DeGiorgi.MemW1pWitness.add,
      DeGiorgi.MemW1pWitness.smul,neg_one_smul,neg_one_mul,sub_eq_add_neg] using w.isWeakGrad }

theorem differenceWitness_gradLp {Ω : Set E} {u v : E → ℝ}
    (wu : DeGiorgi.MemW1pWitness 2 u Ω) (wv : DeGiorgi.MemW1pWitness 2 v Ω) :
    DeGiorgi.gradLpOfWitness (differenceWitness wu wv)=
      DeGiorgi.gradLpOfWitness wu-DeGiorgi.gradLpOfWitness wv := by
  unfold DeGiorgi.gradLpOfWitness
  exact (MemLp.toLp_congr _ _ (EventuallyEq.rfl)).trans
    (MemLp.toLp_sub wu.weakGrad_memLp wv.weakGrad_memLp)

/-- A geometry-only constant controls the true L2 norm of every weak harmonic
replacement by the actual lifting and its gradient. -/
theorem weak_harmonic_l2_stability {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) :
    ∃ C : ℝ,0<C ∧ ∀ (H N : E → ℝ), IsWeakHarmonic Ω H →
      ∀ (wH : DeGiorgi.MemW1pWitness 2 H Ω) (wN : DeGiorgi.MemW1pWitness 2 N Ω),
      DeGiorgi.MemH01 (fun x=>H x-N x) Ω →
      ‖DeGiorgi.gradLpOfWitness wH‖≤‖DeGiorgi.gradLpOfWitness wN‖ ∧
      l2Size Ω H≤l2Size Ω N+C*‖DeGiorgi.gradLpOfWitness wN‖ := by
  obtain ⟨Cp,hCp,hP⟩ := exists_h01_poincare_bound hΩ hΩb
  refine ⟨2*Cp,by positivity,?_⟩
  intro H N hH wH wN ht
  have he := (weak_harmonic_gradient_energy hH wH wN ht).2
  have hp := hP _ ht (differenceWitness wH wN)
  rw [differenceWitness_gradLp] at hp
  have hg : ‖DeGiorgi.gradLpOfWitness wH-DeGiorgi.gradLpOfWitness wN‖≤
      2*‖DeGiorgi.gradLpOfWitness wN‖ :=
    (norm_sub_le _ _).trans (by linarith)
  have hv := l2Size_add_le (wH.memLp.sub wN.memLp) wN.memLp
  change l2Size Ω (fun x=>(H x-N x)+N x)≤_ at hv
  simp only [sub_add_cancel] at hv
  change l2Size Ω H≤l2Size Ω (fun x=>H x-N x)+l2Size Ω N at hv
  refine ⟨he,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hg hCp.le]

/-- Genuine continuity of harmonic replacement in the H1 data. The two
gradients and all differences are actual Sobolev derivatives. -/
theorem weak_harmonic_replacement_stability {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) :
    ∃ C : ℝ,0<C ∧ ∀ (H K N M : E → ℝ),
      IsWeakHarmonic Ω H → IsWeakHarmonic Ω K →
      ∀ (wH : DeGiorgi.MemW1pWitness 2 H Ω) (wK : DeGiorgi.MemW1pWitness 2 K Ω)
        (wN : DeGiorgi.MemW1pWitness 2 N Ω) (wM : DeGiorgi.MemW1pWitness 2 M Ω),
      DeGiorgi.MemH01 (fun x=>H x-N x) Ω →
      DeGiorgi.MemH01 (fun x=>K x-M x) Ω →
      ‖DeGiorgi.gradLpOfWitness wH-DeGiorgi.gradLpOfWitness wK‖≤
        ‖DeGiorgi.gradLpOfWitness wN-DeGiorgi.gradLpOfWitness wM‖ ∧
      l2Size Ω (fun x=>H x-K x)≤l2Size Ω (fun x=>N x-M x)+
        C*‖DeGiorgi.gradLpOfWitness wN-DeGiorgi.gradLpOfWitness wM‖ := by
  obtain ⟨C,hC,hb⟩ := weak_harmonic_l2_stability hΩ hΩb
  refine ⟨C,hC,?_⟩
  intro H K N M hH hK wH wK wN wM htH htK
  have hh : IsWeakHarmonic Ω (fun x=>H x-K x) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using hH.add hΩ (hK.smul hΩ (-1))
  have ht : DeGiorgi.MemH01 (fun x=>(H x-K x)-(N x-M x)) Ω := by
    convert htH.add (htK.smul (-1)) using 1
    ext x
    ring
  simpa only [differenceWitness_gradLp] using
    hb _ _ hh (differenceWitness wH wK) (differenceWitness wN wM) ht

end RadialPower.SignedGreen
