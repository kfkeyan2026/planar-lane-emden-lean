import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option warningAsError true

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RadialPower.ReducedEquations

abbrev E := EuclideanSpace ℝ (Fin 2)

private lemma weighted_average_close
    {Ω : Set E} {f F : E → ℝ} {c ε : ℝ}
    (hf : IntegrableOn f Ω)
    (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_mass : (∫ z in Ω, f z) = 1)
    (hF : IntegrableOn (fun z => f z * F z) Ω)
    (hclose : ∀ z ∈ Function.support f, |F z - c| ≤ ε) :
    |(∫ z in Ω, f z * F z) - c| ≤ ε := by
  have hidentity :
      (∫ z in Ω, f z * F z) - c =
        ∫ z in Ω, f z * (F z - c) := by
    simp only [mul_sub]
    rw [integral_sub hF (hf.mul_const c), integral_mul_const, hf_mass]
    ring
  rw [hidentity]
  have hbound :
      ‖∫ z in Ω, f z * (F z - c)‖ ≤
        ∫ z in Ω, ε * f z := by
    apply norm_integral_le_of_norm_le (hf.const_mul ε)
    exact Filter.Eventually.of_forall (fun z => by
      by_cases hz : f z = 0
      · simp [hz]
      · have hc := hclose z hz
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg z),
          mul_comm ε (f z)] using
          mul_le_mul_of_nonneg_left hc (hf_nonneg z))
  simpa only [Real.norm_eq_abs, integral_const_mul, hf_mass, mul_one] using hbound

private lemma kernel_weight_integrable
    {Ω : Set E} (hΩ : IsOpen Ω) {K : E × E → ℝ}
    (hK : ContinuousOn K
      {z : E × E | z.1 ∈ Ω ∧ z.2 ∈ Ω ∧ z.1 ≠ z.2})
    {g : E → ℝ}
    (hg : Continuous g) (hgcompact : HasCompactSupport g)
    (hgsupport : tsupport g ⊆ Ω)
    {u : E} (hu : u ∈ Ω)
    (hdisjoint : ∀ v ∈ tsupport g, u ≠ v) :
    Integrable (fun v => g v * K (u, v)) := by
  let S : Set E := {v | v ∈ Ω ∧ u ≠ v}
  have hS : IsOpen S := by
    exact hΩ.inter (isOpen_ne_fun continuous_const continuous_id)
  have hsection : ContinuousOn (fun v => K (u, v)) S := by
    apply hK.comp (continuous_const.prodMk continuous_id).continuousOn
    intro v hv
    exact ⟨hu, hv.1, hv.2⟩
  have hcontinuous : Continuous (fun v => g v * K (u, v)) := by
    rw [continuous_iff_continuousAt]
    intro v
    by_cases hv : v ∈ tsupport g
    · exact hg.continuousAt.mul
        (hsection.continuousAt
          (hS.mem_nhds ⟨hgsupport hv, hdisjoint v hv⟩))
    · have heq :
          (fun w => g w * K (u, w)) =ᶠ[𝓝 v] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hv] with w hw
        have hgw : g w = 0 :=
          image_eq_zero_of_notMem_tsupport hw
        simp [hgw]
      exact continuousAt_const.congr_of_eventuallyEq heq
  have hcompact : HasCompactSupport (fun v => g v * K (u, v)) := by
    exact hgcompact.mul_right
  exact hcontinuous.integrable_of_hasCompactSupport hcompact

theorem reducedKernelReciprocitySymmetry
    {Ω : Set E} (hΩ : IsOpen Ω) {K : E × E → ℝ}
    (hK : ContinuousOn K
      {z : E × E | z.1 ∈ Ω ∧ z.2 ∈ Ω ∧ z.1 ≠ z.2})
    (hrec : ∀ f g : E → ℝ,
      Continuous f → HasCompactSupport f → tsupport f ⊆ Ω →
      Continuous g → HasCompactSupport g → tsupport g ⊆ Ω →
      IntegrableOn (fun x => f x * (∫ y in Ω, g y * K (x, y))) Ω ∧
      IntegrableOn (fun x => g x * (∫ y in Ω, f y * K (x, y))) Ω ∧
      (∫ x in Ω, f x * (∫ y in Ω, g y * K (x, y))) =
        ∫ x in Ω, g x * (∫ y in Ω, f y * K (x, y)))
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hne : x ≠ y) :
    K (x, y) = K (y, x) := by
  by_contra hneq
  have hd : 0 < |K (x, y) - K (y, x)| :=
    abs_pos.mpr (sub_ne_zero.mpr hneq)
  let ε : ℝ := |K (x, y) - K (y, x)| / 4
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  let D : Set (E × E) :=
    {z | z.1 ∈ Ω ∧ z.2 ∈ Ω ∧ z.1 ≠ z.2}
  have hD : IsOpen D := by
    exact (hΩ.preimage continuous_fst).inter
      ((hΩ.preimage continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))
  have hcxy : ContinuousAt K (x, y) :=
    hK.continuousAt (hD.mem_nhds ⟨hx, hy, hne⟩)
  have hcyx : ContinuousAt K (y, x) :=
    hK.continuousAt (hD.mem_nhds ⟨hy, hx, Ne.symm hne⟩)
  obtain ⟨δ₁, hδ₁, hosc₁⟩ :=
    Metric.continuousAt_iff.mp hcxy ε hε
  obtain ⟨δ₂, hδ₂, hosc₂⟩ :=
    Metric.continuousAt_iff.mp hcyx ε hε
  obtain ⟨rx, hrx, hballx⟩ := Metric.isOpen_iff.mp hΩ x hx
  obtain ⟨ry, hry, hbally⟩ := Metric.isOpen_iff.mp hΩ y hy
  have hdist : 0 < dist x y := dist_pos.mpr hne
  have hmin :
      0 < min rx (min ry (min δ₁ (min δ₂ (dist x y / 3)))) := by
    positivity
  obtain ⟨r, hr, hrbound⟩ := exists_between hmin
  obtain ⟨hrrx, hrrest₁⟩ := lt_min_iff.mp hrbound
  obtain ⟨hrry, hrrest₂⟩ := lt_min_iff.mp hrrest₁
  obtain ⟨hrδ₁, hrrest₃⟩ := lt_min_iff.mp hrrest₂
  obtain ⟨hrδ₂, hrdist⟩ := lt_min_iff.mp hrrest₃
  have hclosedx : closedBall x r ⊆ Ω := by
    intro u hu
    exact hballx (lt_of_le_of_lt (mem_closedBall.mp hu) hrrx)
  have hclosedy : closedBall y r ⊆ Ω := by
    intro v hv
    exact hbally (lt_of_le_of_lt (mem_closedBall.mp hv) hrry)
  have hseparate :
      ∀ u ∈ closedBall x r, ∀ v ∈ closedBall y r, u ≠ v := by
    intro u hu v hv huv
    have hux : dist u x ≤ r := mem_closedBall.mp hu
    have hvy : dist v y ≤ r := mem_closedBall.mp hv
    have ht := dist_triangle x u y
    rw [dist_comm x u] at ht
    rw [← huv] at hvy
    linarith
  have hlocal₁ :
      ∀ u ∈ closedBall x r, ∀ v ∈ closedBall y r,
        |K (u, v) - K (x, y)| ≤ ε := by
    intro u hu v hv
    have hp : dist (u, v) (x, y) < δ₁ := by
      rw [Prod.dist_eq]
      exact max_lt
        (lt_of_le_of_lt (mem_closedBall.mp hu) hrδ₁)
        (lt_of_le_of_lt (mem_closedBall.mp hv) hrδ₁)
    have hh := hosc₁ hp
    simpa only [Real.dist_eq] using le_of_lt hh
  have hlocal₂ :
      ∀ v ∈ closedBall y r, ∀ u ∈ closedBall x r,
        |K (v, u) - K (y, x)| ≤ ε := by
    intro v hv u hu
    have hp : dist (v, u) (y, x) < δ₂ := by
      rw [Prod.dist_eq]
      exact max_lt
        (lt_of_le_of_lt (mem_closedBall.mp hv) hrδ₂)
        (lt_of_le_of_lt (mem_closedBall.mp hu) hrδ₂)
    have hh := hosc₂ hp
    simpa only [Real.dist_eq] using le_of_lt hh
  let bx : ContDiffBump x :=
    ⟨r / 2, r, by positivity, by linarith⟩
  let by_ : ContDiffBump y :=
    ⟨r / 2, r, by positivity, by linarith⟩
  let f : E → ℝ := bx.normed volume
  let g : E → ℝ := by_.normed volume
  have hfcontinuous : Continuous f := bx.continuous_normed
  have hgcontinuous : Continuous g := by_.continuous_normed
  have hfcompact : HasCompactSupport f := bx.hasCompactSupport_normed
  have hgcompact : HasCompactSupport g := by_.hasCompactSupport_normed
  have hfts : tsupport f = closedBall x r := bx.tsupport_normed_eq
  have hgts : tsupport g = closedBall y r := by_.tsupport_normed_eq
  have hfsupport : tsupport f ⊆ Ω := by
    rw [hfts]
    exact hclosedx
  have hgsupport : tsupport g ⊆ Ω := by
    rw [hgts]
    exact hclosedy
  have hfclosed : Function.support f ⊆ closedBall x r := by
    intro u hu
    rw [← hfts]
    exact subset_closure hu
  have hgclosed : Function.support g ⊆ closedBall y r := by
    intro v hv
    rw [← hgts]
    exact subset_closure hv
  have hfi : IntegrableOn f Ω := bx.integrable_normed.integrableOn
  have hgi : IntegrableOn g Ω := by_.integrable_normed.integrableOn
  have hfnonneg : ∀ u, 0 ≤ f u := bx.nonneg_normed
  have hgnonneg : ∀ v, 0 ≤ g v := by_.nonneg_normed
  have hfmass : (∫ u in Ω, f u) = 1 := by
    have hz : ∀ u ∉ Ω, f u = 0 := by
      intro u hu
      exact image_eq_zero_of_notMem_tsupport
        (fun h => hu (hfsupport h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact bx.integral_normed
  have hgmass : (∫ v in Ω, g v) = 1 := by
    have hz : ∀ v ∉ Ω, g v = 0 := by
      intro v hv
      exact image_eq_zero_of_notMem_tsupport
        (fun h => hv (hgsupport h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact by_.integral_normed
  obtain ⟨houter₁, houter₂, hequal⟩ :=
    hrec f g hfcontinuous hfcompact hfsupport
      hgcontinuous hgcompact hgsupport
  have hinner₁ :
      ∀ u ∈ Function.support f,
        |(∫ v in Ω, g v * K (u, v)) - K (x, y)| ≤ ε := by
    intro u hu
    have huc := hfclosed hu
    have hi : Integrable (fun v => g v * K (u, v)) :=
      kernel_weight_integrable hΩ hK hgcontinuous hgcompact hgsupport
        (hclosedx huc) (by
          intro v hv
          exact hseparate u huc v (by rwa [hgts] at hv))
    exact weighted_average_close hgi hgnonneg hgmass hi.integrableOn
      (fun v hv => hlocal₁ u huc v (hgclosed hv))
  have hinner₂ :
      ∀ v ∈ Function.support g,
        |(∫ u in Ω, f u * K (v, u)) - K (y, x)| ≤ ε := by
    intro v hv
    have hvc := hgclosed hv
    have hi : Integrable (fun u => f u * K (v, u)) :=
      kernel_weight_integrable hΩ hK hfcontinuous hfcompact hfsupport
        (hclosedy hvc) (by
          intro u hu
          exact Ne.symm (hseparate u (by rwa [hfts] at hu) v hvc))
    exact weighted_average_close hfi hfnonneg hfmass hi.integrableOn
      (fun u hu => hlocal₂ v hvc u (hfclosed hu))
  have havg₁ :=
    weighted_average_close hfi hfnonneg hfmass houter₁ hinner₁
  have havg₂ :=
    weighted_average_close hgi hgnonneg hgmass houter₂ hinner₂
  rw [← hequal] at havg₂
  let J : ℝ := ∫ u in Ω, f u * (∫ v in Ω, g v * K (u, v))
  have htriangle :
      |K (x, y) - K (y, x)| ≤
        |J - K (x, y)| + |J - K (y, x)| := by
    calc
      |K (x, y) - K (y, x)| =
          |(K (x, y) - J) + (J - K (y, x))| := by
            rw [sub_add_sub_cancel]
      _ ≤ |K (x, y) - J| + |J - K (y, x)| :=
        abs_add_le _ _
      _ = |J - K (x, y)| + |J - K (y, x)| := by
        rw [abs_sub_comm (K (x, y)) J]
  dsimp [J] at htriangle
  dsimp [ε] at havg₁ havg₂
  linarith only [hd, havg₁, havg₂, htriangle]

end RadialPower.ReducedEquations
