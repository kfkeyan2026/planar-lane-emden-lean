import FiniteTailAffineJets
import FiniteTailWeightedComposition
import PowerParameterComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

def reciprocalSource (d : ComplexPotentialData) (p : SquaredProfileParameter) (r : ℝ) : ℝ :=
  RadialPower.parameterPower p.1 (d.powerArgument p.2 r)

/-- The actual source chain rule in physical reciprocal coordinates.
The only outer bound is on actual mixed power jets; the affine evaluation
map contributes precisely the available logarithmic weights. -/
theorem reciprocalSource_comp_jet_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ComplexPotentialData) {f : E → SquaredProfileParameter} {x : E}
    (n : ℕ) (hf : ContDiffAt ℝ n f x) {C M A : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hjet : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ C)
    {r : ℝ} (hr : 0 ≤ r)
    (hweight : globalLogWeight d.B r ≤ M*radialLogWeight r)
    (hp : 0 < (f x).1) (horder : (n:ℝ)*(f x).1 < 1)
    (houter : ∀ i ≤ n,
      ‖iteratedFDerivWithin ℝ i
        (fun z : ℝ×ℝ => RadialPower.parameterPower z.1 z.2) {z | 0 ≤ z.1}
        ((f x).1,d.powerArgument (f x).2 r)‖*radialLogWeight r^n ≤ A) :
    ContDiffAt ℝ n (fun y => d.reciprocalSource (f y) r) x ∧
      ‖iteratedFDeriv ℝ n (fun y => d.reciprocalSource (f y) r) x‖ ≤
        n.factorial*A*(M*C)^n := by
  let g : E → ℝ×ℝ := fun y => (0,d.base r)+d.profileCoordinatesLinear r (f y)
  have hg : ContDiffAt ℝ n g x := contDiffAt_const.add
    ((d.profileCoordinatesLinear r).contDiff.contDiffAt.comp x hf)
  have hgx : g x=((f x).1,d.powerArgument (f x).2 r) := by
    ext <;> simp [g,profileCoordinatesLinear_apply,powerArgument]
  have hF := RadialPower.parameterPower_contDiffAt_positive n
    (x := ((f x).1,d.powerArgument (f x).2 r)) hp ((lt_div_iff₀ hp).mpr horder)
  have hFg : ContDiffAt ℝ n
      (fun z : ℝ×ℝ => RadialPower.parameterPower z.1 z.2) (g x) := by rwa [hgx]
  have hW : 1 ≤ M*radialLogWeight r :=
    one_le_mul_of_one_le_of_one_le hM (radialLogWeight_ge_one hr)
  have hinner := RadialPower.norm_iteratedFDeriv_affine_comp_le_pow hf hC hjet
    (d.profileCoordinatesLinear r) (0,d.base r) hW
    ((d.profileCoordinatesLinear_norm hr).trans hweight)
  have hb := RadialPower.norm_iteratedFDeriv_comp_weighted_le n hg hFg
    (A := A) (C := M*C) (radialLogWeight_pos hr) (fun i hi => ?_) (fun i hi hin => ?_)
  · have he : (fun z : ℝ×ℝ => RadialPower.parameterPower z.1 z.2) ∘ g =
        (fun y => d.reciprocalSource (f y) r) := by
      funext y
      simp [Function.comp_apply,g,reciprocalSource,profileCoordinatesLinear_apply,powerArgument]
    exact ⟨by simpa only [he] using hFg.comp x hg,by simpa only [he] using hb⟩
  · rw [hgx,←iteratedFDerivWithin_eq_iteratedFDeriv RadialPower.parameter_halfplane_uniqueDiff
      (hF.of_le (by exact_mod_cast hi)) hp.le]
    exact houter i hi
  · convert! hinner i hi hin using 1
    ring

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.reciprocalSource_comp_jet_bound
