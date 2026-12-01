import LinearExteriorEnvelope
import LinearResidualWeightIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators ENNReal
namespace RadialPower.LinearInverse
open Residual ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem scaled_weight_eq_potential_tail (σ:ℝ) {δ:ℝ} (hδ:0<δ) (ξ:E) :
    scaledBubbleWeight σ δ ξ=potentialBubbleTail (2+σ) δ ξ := by
  funext x
  simp only [scaledBubbleWeight,potentialBubbleTail,Real.rpow_neg (by positivity : 0≤1+‖x-ξ‖/δ)]
  field_simp

theorem continuous_closed_source_memLp_top {Ω:Set E} (hΩ:MeasurableSet Ω)
    (hb:Bornology.IsBounded Ω) {f:E→ℝ} (hf:ContinuousOn f (closure Ω)) :
    MemLp f ∞ (volume.restrict Ω) := by
  obtain ⟨C,hC⟩:=hb.isCompact_closure.exists_bound_of_continuousOn hf
  exact memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable hΩ) C
    ((ae_restrict_mem hΩ).mono (fun x hx=>hC x (subset_closure hx)))

theorem pointwise_small_source_norms {S:Set E} (hS:MeasurableSet S)
    (hfinite:volume S≠∞) {f:ℕ→E→ℝ} {b:ℕ→ℝ}
    (hbn:∀n,0≤b n) (hbl:Tendsto b atTop (𝓝 0))
    (hbound:∀ᶠn in atTop,∀x∈S,|f n x|≤b n) :
    Tendsto (fun n=>(eLpNorm (f n) ∞ (volume.restrict S)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫x in S,|f n x|) atTop (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hfinite
  have he:∀ᶠn in atTop,(eLpNorm (f n) ∞ (volume.restrict S)).toReal≤b n := by
    filter_upwards [hbound] with n hn
    have hh:eLpNorm (f n) ∞ (volume.restrict S)≤ENNReal.ofReal (b n) := by
      have hh':∀ᵐx ∂volume.restrict S,‖f n x‖≤b n :=
        (ae_restrict_mem hS).mono (fun x hx=>by simpa only [Real.norm_eq_abs] using hn x hx)
      simpa using eLpNorm_le_of_ae_bound (p:=∞) (μ:=volume.restrict S) hh'
    simpa only [ENNReal.toReal_ofReal (hbn n)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  have hi:∀ᶠn in atTop,(∫x in S,|f n x|)≤b n*(volume S).toReal := by
    filter_upwards [hbound] with n hn
    have hh:=norm_integral_le_of_norm_le_const (μ:=volume.restrict S)
      (f:=fun x=>|f n x|) ((ae_restrict_mem hS).mono (fun x hx=>by
        simpa only [Real.norm_eq_abs,abs_abs] using hn x hx))
    have hnon:0≤∫x in S,|f n x| := integral_nonneg (fun x=>abs_nonneg (f n x))
    simpa only [Real.norm_eq_abs,abs_of_nonneg hnon,Measure.real,Measure.restrict_apply_univ] using hh
  exact ⟨squeeze_zero' (Eventually.of_forall (fun _=>ENNReal.toReal_nonneg)) he hbl,
    squeeze_zero' (Eventually.of_forall (fun _=>integral_nonneg (fun _=>abs_nonneg _))) hi
      (by simpa only [zero_mul] using hbl.mul_const (volume S).toReal)⟩

/-- A concrete sum of shrinking power kernels plus star-weighted small data
has bounded total variation and genuinely small exterior L1 and L-infinity
norms. The moving centers and the original domain remain explicit. -/
theorem source_envelope_bounds {N:ℕ} {Ω:Set E}
    (hΩ:MeasurableSet Ω) (hb:Bornology.IsBounded Ω) {m σ C:ℝ}
    (hm : 2 < m) (hσ : 0 < σ) (hC : 0 ≤ C)
    (δ:ℕ→Fin N→ℝ) (hδ:∀n i,0<δ n i)
    (hδ0:∀i,Tendsto (fun n=>δ n i) atTop (𝓝 0))
    (ξn:ℕ→Fin N→E) (ξ:Fin N→E)
    (hξ:∀i,Tendsto (fun n=>ξn n i) atTop (𝓝 (ξ i)))
    {a r:ℕ→ℝ} (ha:∀n,0≤a n) (hr:∀n,0≤r n)
    (ha0:Tendsto a atTop (𝓝 0)) (hr0:Tendsto r atTop (𝓝 0))
    {f:ℕ→E→ℝ} (hf:∀n,ContinuousOn (f n) (closure Ω))
    (hbound:∀ᶠn in atTop,∀x∈Ω,|f n x|≤
      C*(∑i,potentialBubbleTail m (δ n i) (ξn n i) x)+
        a n*residualWeight σ (δ n) (ξn n) x+r n) :
    (∀n,MemLp (f n) ∞ (volume.restrict Ω)) ∧
      (∃D:ℝ,0≤D ∧ ∀n,(∫x in Ω,|f n x|)≤D) ∧
      ∀ρ:ℝ,0<ρ→
        Tendsto (fun n=>(eLpNorm (f n) ∞ (volume.restrict (Ω\⋃i,ball (ξ i) ρ))).toReal) atTop (𝓝 0) ∧
        Tendsto (fun n=>∫x in Ω\⋃i,ball (ξ i) ρ,|f n x|) atTop (𝓝 0) := by
  classical
  have hfi:∀n,IntegrableOn (f n) Ω := fun n=>
    ((hf n).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have htailI:∀n i,Integrable (potentialBubbleTail m (δ n i) (ξn n i)) :=
    fun n i=>integrable_scaled_decay m (δ n i) (ξn n i) hm (hδ n i)
  have htailM:∀n i,(∫x in Ω,potentialBubbleTail m (δ n i) (ξn n i) x)≤decayMass m := by
    intro n i
    apply (setIntegral_le_integral (htailI n i) (ae_of_all _ (fun x=>by
      have hd:=hδ n i
      dsimp [potentialBubbleTail]
      positivity))).trans_eq
    exact integral_scaled_decay m (δ n i) (ξn n i) hm (hδ n i)
  obtain ⟨D,hD,hw⟩:=residualWeight_integrable_uniform (n:=N) hb hσ
  have hsumI:∀n,IntegrableOn (fun x=>∑i,potentialBubbleTail m (δ n i) (ξn n i) x) Ω :=
    fun n=>integrable_finsetSum _ (fun i _=>(htailI n i).integrableOn)
  have hmass:∀ᶠn in atTop,(∫x in Ω,|f n x|)≤C*(N*decayMass m)+a n*D+r n*(volume Ω).toReal := by
    filter_upwards [hbound] with n hn
    have hc:IntegrableOn (fun _ : E=>r n) Ω := integrableOn_const hb.measure_lt_top.ne
    have hh:=integral_mono_ae (hfi n).abs
      (((hsumI n).const_mul C).add ((hw (δ n) (ξn n) (hδ n)).1.const_mul (a n)) |>.add hc)
      ((ae_restrict_mem hΩ).mono (fun x hx=>hn x hx))
    simp only [Pi.add_apply] at hh
    have he:=integral_add (((hsumI n).const_mul C).add ((hw (δ n) (ξn n) (hδ n)).1.const_mul (a n))) hc
    have he2:=integral_add ((hsumI n).const_mul C) ((hw (δ n) (ξn n) (hδ n)).1.const_mul (a n))
    simp only [Pi.add_apply] at he he2
    rw [he,he2,integral_const_mul,integral_const_mul,integral_const,measureReal_restrict_apply_univ] at hh
    rw [integral_finsetSum _ (fun i _=>(htailI n i).integrableOn)] at hh
    have hs:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>htailM n i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    have hwM: (∫x in Ω,residualWeight σ (δ n) (ξn n) x)≤D := (hw (δ n) (ξn n) (hδ n)).2
    have h1:=mul_le_mul_of_nonneg_left hs hC
    have h2:=mul_le_mul_of_nonneg_left hwM (ha n)
    simpa only [Measure.real,smul_eq_mul,mul_comm (volume Ω).toReal] using hh.trans
      (add_le_add (add_le_add h1 h2) le_rfl)
  have hmasslim:Tendsto (fun n=>C*(N*decayMass m)+a n*D+r n*(volume Ω).toReal)
      atTop (𝓝 (C*(N*decayMass m))) := by
    simpa only [zero_mul,add_zero] using (tendsto_const_nhds.add (ha0.mul_const D)).add (hr0.mul_const (volume Ω).toReal)
  obtain ⟨L,hL⟩:=hmasslim.bddAbove_range
  have hbd:IsBoundedUnder (·≤·) atTop (fun n=>∫x in Ω,|f n x|) :=
    ⟨L,hmass.mono (fun n hn=>hn.trans (hL ⟨n,rfl⟩))⟩
  obtain ⟨Q,hQ⟩:=hbd.bddAbove_range
  refine ⟨fun n=>continuous_closed_source_memLp_top hΩ hb (hf n),
    ⟨max 0 Q,le_max_left _ _,fun n=>(hQ ⟨n,rfl⟩).trans (le_max_right _ _)⟩,?_⟩
  intro ρ hρ
  obtain ⟨b,hbn,hb0,hbpt⟩:=finite_decay_exterior_envelope hm δ hδ hδ0 ξn ξ hξ hρ
  obtain ⟨d,hdn,hd0,hdpt⟩:=finite_decay_exterior_envelope (show 2<2+σ by linarith) δ hδ hδ0 ξn ξ hξ hρ
  let q:=fun n=>C*b n+a n*(1+d n)+r n
  have hqn:∀n,0≤q n := fun n=>add_nonneg (add_nonneg (mul_nonneg hC (hbn n))
    (mul_nonneg (ha n) (by linarith [hdn n]))) (hr n)
  have hq0:Tendsto q atTop (𝓝 0) := by
    simpa only [q,mul_zero,zero_mul,zero_add,add_zero] using
      ((hb0.const_mul C).add (ha0.mul (tendsto_const_nhds.add hd0))).add hr0
  have hqp:∀ᶠn in atTop,∀x∈Ω\⋃i,ball (ξ i) ρ,|f n x|≤q n := by
    filter_upwards [hbound,hbpt,hdpt] with n hn hbn' hdn' x hx
    apply (hn x hx.1).trans
    have hwEq:residualWeight σ (δ n) (ξn n) x=1+∑i,potentialBubbleTail (2+σ) (δ n i) (ξn n i) x := by
      dsimp only [residualWeight]
      simp_rw [scaled_weight_eq_potential_tail σ (hδ n _)]
    rw [hwEq]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hbn' x hx.2) hC)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hdn' x hx.2)) (ha n))) le_rfl
  exact pointwise_small_source_norms (hΩ.diff (MeasurableSet.iUnion (fun _=>measurableSet_ball)))
    (ne_of_lt ((measure_mono sdiff_subset).trans_lt hb.measure_lt_top)) hqn hq0 hqp

end RadialPower.LinearInverse
