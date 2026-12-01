import FiniteExpansionSquaredPotential
import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem iteratedFDeriv_comp_linear_local
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (n : ℕ) (L : E →L[ℝ] F) {f : F → G} {x : E}
    (hf : ContDiffAt ℝ n f (L x)) :
    iteratedFDeriv ℝ n (f ∘ L) x =
      (iteratedFDeriv ℝ n f (L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨u,hu,hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨v,hvu,hv,hx⟩ := mem_nhds_iff.mp hu
  have hpre : IsOpen (L ⁻¹' v) := hv.preimage L.continuous
  have hh := L.iteratedFDerivWithin_comp_right (hfu.mono hvu) hv.uniqueDiffOn
    hpre.uniqueDiffOn hx (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hpre hx,
    iteratedFDerivWithin_of_isOpen n hv hx] at hh
  exact hh

end RadialPower

namespace RadialShooting.ComplexPotentialData

def profileCoordinatesLinear (d : ComplexPotentialData) (r : ℝ) :
    SquaredProfileParameter →L[ℝ] ℝ×ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ LogProfileSpace).prod
    ((globalLogWeight d.B r) • ((Complex.reCLM.comp
      (BoundedContinuousFunction.evalCLM ℝ ⟨max r 0,le_max_right r 0⟩)).comp
        (ContinuousLinearMap.snd ℝ ℝ LogProfileSpace)))

theorem profileCoordinatesLinear_apply (d : ComplexPotentialData) (r : ℝ)
    (p : SquaredProfileParameter) :
    d.profileCoordinatesLinear r p=(p.1,globalLogWeight d.B r*(profileExtend p.2 r).re) := rfl

theorem profileCoordinatesLinear_norm (d : ComplexPotentialData) {r : ℝ} (hr : 0 ≤ r) :
    ‖d.profileCoordinatesLinear r‖ ≤ globalLogWeight d.B r := by
  have hW : 1 ≤ globalLogWeight d.B r := (radialLogWeight_ge_one hr).trans
    (globalLogWeight_comparable d.B_nonneg d.B_integrable hr).1
  apply ContinuousLinearMap.opNorm_le_bound _ (globalLogWeight_pos d.B hr).le
  intro p
  rw [profileCoordinatesLinear_apply,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
    abs_of_pos (globalLogWeight_pos d.B hr)]
  apply max_le
  · exact (norm_fst_le p).trans (le_mul_of_one_le_left (norm_nonneg p) hW)
  · exact mul_le_mul_of_nonneg_left
      (((Complex.abs_re_le_norm _).trans (profileExtend_norm p.2 r)).trans (norm_snd_le p))
      (globalLogWeight_pos d.B hr).le

/-- Exact actual Banach source jets. Each direction is evaluated before
integration; no measurability assertion for r ↦ evaluation operator is made. -/
theorem squaredSource_iteratedFDeriv (d : ComplexPotentialData) (n : ℕ) (r : ℝ)
    {p : SquaredProfileParameter} (hp : (n:ℝ)*p.1^2 < 1) :
    iteratedFDeriv ℝ n (fun q => d.squaredSource q r) p =
      (iteratedFDeriv ℝ n RadialPower.squaredParameterSource (p.1,d.powerArgument p.2 r)).compContinuousLinearMap
        (fun _ => d.profileCoordinatesLinear r) := by
  let f : ℝ×ℝ → ℝ := fun z => RadialPower.squaredParameterSource (z+(0,d.base r))
  have hf : ContDiffAt ℝ n f (d.profileCoordinatesLinear r p) := by
    have hbase := RadialPower.squaredParameterSource_contDiffAt n
      (p := d.profileCoordinatesLinear r p+(0,d.base r))
      (by simpa only [profileCoordinatesLinear_apply,Prod.fst_add,add_zero] using hp)
    exact hbase.comp (f := fun z : ℝ×ℝ => z+(0,d.base r))
      (d.profileCoordinatesLinear r p) (contDiffAt_id.add contDiffAt_const)
  have hh := RadialPower.iteratedFDeriv_comp_linear_local n (d.profileCoordinatesLinear r) hf
  have he : f ∘ d.profileCoordinatesLinear r=(fun q => d.squaredSource q r) := by
    funext q
    simp [f,Function.comp_apply,profileCoordinatesLinear_apply,RadialPower.squaredParameterSource,
      squaredSource,powerArgument,add_comm]
  rw [he] at hh
  dsimp [f] at hh
  rw [iteratedFDeriv_comp_add_right] at hh
  have hc : d.profileCoordinatesLinear r p+(0,d.base r)=(p.1,d.powerArgument p.2 r) := by
    rw [profileCoordinatesLinear_apply]
    ext <;> simp [powerArgument,add_comm]
  rw [hc] at hh
  exact hh

theorem squaredSource_iteratedFDeriv_norm (d : ComplexPotentialData) (n : ℕ) {r : ℝ}
    (hr : 0 ≤ r) {p : SquaredProfileParameter} (hp : (n:ℝ)*p.1^2 < 1) :
    ‖iteratedFDeriv ℝ n (fun q => d.squaredSource q r) p‖ ≤
      ‖iteratedFDeriv ℝ n RadialPower.squaredParameterSource (p.1,d.powerArgument p.2 r)‖*
        (globalLogWeight d.B r)^n := by
  rw [d.squaredSource_iteratedFDeriv n r hp]
  have hh := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n RadialPower.squaredParameterSource (p.1,d.powerArgument p.2 r))
    (fun _ : Fin n => d.profileCoordinatesLinear r)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (d.profileCoordinatesLinear_norm hr) n) (norm_nonneg _))

theorem squaredSource_directionalJet_continuousOn (d : ComplexPotentialData) (n : ℕ)
    {p : SquaredProfileParameter} (hp : (n:ℝ)*p.1^2 < 1)
    (h : Fin n → SquaredProfileParameter) :
    ContinuousOn (fun r => iteratedFDeriv ℝ n (fun q => d.squaredSource q r) p h) (Ici 0) := by
  have hc : ContinuousOn (fun r =>
      iteratedFDeriv ℝ n RadialPower.squaredParameterSource (p.1,d.powerArgument p.2 r)) (Ici 0) := by
    intro r hr
    exact ((RadialPower.squaredParameterSource_contDiffAt n
      (p := (p.1,d.powerArgument p.2 r)) hp).continuousAt_iteratedFDeriv (k := n) le_rfl).comp_continuousWithinAt
        (f := fun t => (p.1,d.powerArgument p.2 t))
        (continuousWithinAt_const.prodMk (d.powerArgument_continuousOn p.2 r hr))
  have hd : ContinuousOn (fun r => fun i : Fin n => d.profileCoordinatesLinear r (h i)) (Ici 0) := by
    apply continuousOn_pi.mpr
    intro i
    change ContinuousOn (fun r => ((h i).1,globalLogWeight d.B r*(profileExtend (h i).2 r).re)) (Ici 0)
    exact continuousOn_const.prodMk ((globalLogWeight_continuousOn d.B_continuous).mul
      (Complex.continuous_re.comp (profileExtend_continuous (h i).2)).continuousOn)
  have hh := continuous_eval.comp_continuousOn (hc.prodMk hd)
  apply hh.congr
  intro r hr
  dsimp only [Function.comp_apply]
  rw [d.squaredSource_iteratedFDeriv n r hp]
  rfl

end RadialShooting.ComplexPotentialData

#print axioms RadialPower.iteratedFDeriv_comp_linear_local
#print axioms RadialShooting.ComplexPotentialData.squaredSource_iteratedFDeriv
#print axioms RadialShooting.ComplexPotentialData.squaredSource_iteratedFDeriv_norm
#print axioms RadialShooting.ComplexPotentialData.squaredSource_directionalJet_continuousOn
