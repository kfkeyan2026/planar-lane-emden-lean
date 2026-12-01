import PaperConstructionGreenCompactBounds
import PaperTransportGreenKernelCurves

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching.C1Algebra MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform actual Green transport on the entire original open domain,
away from the moving pole. The pole derivative is bounded through the true
harmonic boundary lifting in the uniform norm on the whole closure. -/
theorem canonical_green_exterior_curve_bound {Ω K : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ K, ∀ x ∈ Ω, ρ ≤ ‖x-q‖ →
    ∀ a b : E, ‖a‖ ≤ B → ‖b‖ ≤ 1 →
      BoundAt (fun t : ℝ => canonicalGreen hΩ hb hgraph (x+t • a,q+t • b)) 0 C := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨A,hA,hspace⟩ := (canonicalGreen_closed_compact_jets hΩ hb hgraph hholder hα₀ hα₀1 hK hKΩ hρ).1
  obtain ⟨D,hD,hpole⟩ := regularPartMap_compact_value_derivative_bound hΩ hb hgraph hK hKΩ
  let C := 1+A+A*B+(1/ρ)/(2*Real.pi)+D
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro q hq x hx hfar a b ha hb'
  have hxcl := subset_closure hx
  have hqΩ := hKΩ hq
  have hnpos : 0 < ‖x-q‖ := hρ.trans_le hfar
  have hne : x ≠ q := sub_ne_zero.mp (norm_pos_iff.mp hnpos)
  have hopen : IsOpen {y : E×E | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hF : DifferentiableAt ℝ (canonicalGreen hΩ hb hgraph) (x,q) :=
    (((canonicalGreen_contDiffOn_one hΩ hb hgraph) (x,q) ⟨hx,hqΩ,hne⟩).contDiffAt
      (hopen.mem_nhds ⟨hx,hqΩ,hne⟩)).differentiableAt (by norm_num)
  have hR : DifferentiableAt ℝ (fun r => regularPartJoint hΩ hb hgraph (x,r)) q := by
    have hj := (((regularPartJoint_contDiffOn_one hΩ hb hgraph) (x,q) ⟨hx,hqΩ⟩).contDiffAt
      ((hΩ.prod hΩ).mem_nhds ⟨hx,hqΩ⟩)).differentiableAt (by norm_num)
    exact hj.comp q (differentiableAt_const x |>.prodMk differentiableAt_id)
  have hRbound : |fderiv ℝ (fun r => regularPartJoint hΩ hb hgraph (x,r)) q b| ≤ D := by
    rw [regularPartJoint_pole_derivative_eq hΩ hb hgraph hqΩ hxcl]
    exact (ContinuousMap.norm_coe_le_norm (fderiv ℝ (regularPartMap hΩ hb hgraph) q b) ⟨x,hxcl⟩).trans
      (((fderiv ℝ (regularPartMap hΩ hb hgraph) q).le_opNorm b).trans
        ((mul_le_mul_of_nonneg_right (hpole q hq).2 (norm_nonneg b)).trans
          (mul_le_of_le_one_right hD.le hb')))
  let N := fderiv ℝ (norm : E → ℝ) (x-q)
  have hNdiff : DifferentiableAt ℝ (norm : E → ℝ) (x-q) :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hne) : ContDiffAt ℝ 1 (norm : E → ℝ) (x-q)).differentiableAt
      (by norm_num)
  have hN : ‖N‖ ≤ 1 := by
    simpa only [N,NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ
      (lipschitzWith_one_norm : LipschitzWith 1 (norm : E → ℝ)) (x₀ := x-q)
  have hnum : |N (-b)| ≤ 1 := by
    exact (N.le_opNorm (-b)).trans (by simpa using mul_le_mul hN hb' (norm_nonneg b) (by norm_num : (0:ℝ)≤1))
  have hnorm := hNdiff.hasFDerivAt.comp q
    ((hasFDerivAt_const (𝕜 := ℝ) x q).sub (hasFDerivAt_id (𝕜 := ℝ) q))
  have hlog := (hnorm.log (ne_of_gt hnpos)).neg.mul_const (2*Real.pi)⁻¹
  have hlogeval : fderiv ℝ (fun r : E => -Real.log ‖x-r‖/(2*Real.pi)) q b =
      -(N (-b)/‖x-q‖)/(2*Real.pi) := by
    convert! congrArg (fun T : E →L[ℝ] ℝ => T b) hlog.fderiv using 1
    simp [N,div_eq_mul_inv,mul_comm]
  have hlogdiff : DifferentiableAt ℝ (fun r : E => -Real.log ‖x-r‖/(2*Real.pi)) q := by
    convert! hlog.differentiableAt using 1
  have hlogbound : |fderiv ℝ (fun r : E => -Real.log ‖x-r‖/(2*Real.pi)) q b| ≤ (1/ρ)/(2*Real.pi) := by
    rw [hlogeval,abs_div,abs_neg,abs_div,abs_of_pos hnpos,abs_of_pos (by positivity : 0<2*Real.pi)]
    exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hnum hnpos.le).trans (one_div_le_one_div_of_le hρ hfar))
      (by positivity)
  have hpo : |fderiv ℝ (fun r => canonicalGreen hΩ hb hgraph (x,r)) q b| ≤ (1/ρ)/(2*Real.pi)+D := by
    change |fderiv ℝ ((fun r : E => -Real.log ‖x-r‖/(2*Real.pi))-
      (fun r => regularPartJoint hΩ hb hgraph (x,r))) q b| ≤ _
    rw [fderiv_sub hlogdiff hR]
    exact (abs_sub _ _).trans (add_le_add hlogbound hRbound)
  obtain ⟨_hc,hjets⟩ := hspace q hq x hxcl hfar
  have hsp : ‖fderiv ℝ (fun y => canonicalGreen hΩ hb hgraph (y,q)) x‖ ≤ A := by
    have hh := hjets 1 (by norm_num)
    rw [norm_iteratedFDerivWithin_one _ (BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hgraph x hxcl),
      fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)] at hh
    exact hh
  apply boundAt_of_hasDerivAt (kernel_translation_hasDerivAt hF a b)
  · have hh := hjets 0 (by norm_num)
    rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at hh
    have hpos : 0≤(1/ρ)/(2*Real.pi) := by positivity
    have hAC : A≤C := by
      dsimp [C]
      nlinarith
    simpa only [zero_smul,add_zero] using hh.trans hAC
  · rw [joint_derivative_split hF a b]
    have hs : |fderiv ℝ (fun y => canonicalGreen hΩ hb hgraph (y,q)) x a| ≤ A*B :=
      ((fderiv ℝ (fun y => canonicalGreen hΩ hb hgraph (y,q)) x).le_opNorm a).trans
        (mul_le_mul hsp ha (norm_nonneg a) hA.le)
    exact (abs_add_le _ _).trans ((add_le_add hs hpo).trans (by dsimp [C]; linarith))

end PlanarArxiv.Construction
