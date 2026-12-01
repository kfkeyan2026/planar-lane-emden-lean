import PaperC2ConvexChart
import PaperClosureGradientExtension
import SignedGreenChartUniformLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- Continuous fields approximating the same interior field are uniformly
Cauchy on every closed-domain compact. A larger compact thickening supplies
interior approach points even for compacts lying wholly on the boundary. -/
theorem compact_continuous_field_cauchy {Ω O : Set E} (hO : IsOpen O)
    (F : ℕ → E → E →L[ℝ] ℝ) (H : E → E →L[ℝ] ℝ)
    (hF : ∀ n, ContinuousOn (F n) (closure Ω ∩ O))
    (ha : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ T, ‖F n x-H x‖ < ε)
    {S : Set E} (hSc : IsCompact S) (hS : S ⊆ closure Ω ∩ O) :
    UniformCauchySeqOn F atTop S := by
  obtain ⟨δ,hδ,hthick⟩ := hSc.exists_cthickening_subset_open hO (fun x hx => (hS hx).2)
  let T : Set E := cthickening δ S ∩ closure Ω
  have hTc : IsCompact T := hSc.cthickening.inter_right isClosed_closure
  have hT : T ⊆ closure Ω ∩ O := fun x hx => ⟨hx.2,hthick hx.1⟩
  have hOT : Ω ∩ T ⊆ closure Ω ∩ O := fun _ hx => hT hx.2
  have hdense (x : E) (hx : x ∈ S) : x ∈ closure (Ω ∩ T) := by
    have hh := mem_closure_interior_thickened_target hδ (fun y hy => (hS hy).1) hx
    simpa only [T,inter_comm (closure Ω)] using hh
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha T hTc hT (ε/4) (by positivity))
  refine ⟨N,fun m hm n hn x hx => ?_⟩
  have : NeBot (𝓝[Ω ∩ T] x) := mem_closure_iff_nhdsWithin_neBot.mp (hdense x hx)
  have ht : Tendsto (fun y => ‖F m y-F n y‖) (𝓝[Ω ∩ T] x) (𝓝 ‖F m x-F n x‖) :=
    (((hF m x (hS hx)).sub (hF n x (hS hx))).mono hOT).norm
  have hb : ‖F m x-F n x‖ ≤ ε/2 := le_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hm' := hN m hm y hy
    have hn' := hN n hn y hy
    calc
      ‖F m y-F n y‖ ≤ ‖F m y-H y‖+‖F n y-H y‖ := by
        simpa only [norm_sub_rev (H y) (F n y)] using
          norm_sub_le_norm_sub_add_norm_sub (F m y) (H y) (F n y)
      _ ≤ ε/2 := by linarith)
  rw [dist_eq_norm]
  exact hb.trans_lt (by linarith)

/-- Completeness constructs one field, with uniform convergence on every
compact subset of the closed domain away from the excluded set. -/
theorem exists_closed_field_limit {Ω O : Set E} (hO : IsOpen O)
    (F : ℕ → E → E →L[ℝ] ℝ) (H : E → E →L[ℝ] ℝ)
    (hF : ∀ n, ContinuousOn (F n) (closure Ω ∩ O))
    (ha : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ O →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω ∩ T, ‖F n x-H x‖ < ε) :
    ∃ G : E → E →L[ℝ] ℝ, ∀ S : Set E, IsCompact S → S ⊆ closure Ω ∩ O →
      TendstoUniformlyOn F G atTop S := by
  classical
  have hex (x : E) : ∃ b : E →L[ℝ] ℝ,
      x ∈ closure Ω ∩ O → Tendsto (fun n => F n x) atTop (𝓝 b) := by
    by_cases hx : x ∈ closure Ω ∩ O
    · obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete
        ((compact_continuous_field_cauchy hO F H hF ha isCompact_singleton
          (singleton_subset_iff.mpr hx)).cauchySeq (mem_singleton x))
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  choose G hG using hex
  exact ⟨G,fun S hSc hS =>
    (compact_continuous_field_cauchy hO F H hF ha hSc hS).tendstoUniformlyOn_of_tendsto
      (fun x hx => hG x (hS hx))⟩

/-- Local uniform convergence of derivatives in actual C2 closed-domain
charts gives the derivative of the limit, including its boundary values. -/
theorem C2_closed_local_C1_uniform_limit {Ω O : Set E}
    (hΩ : IsOpen Ω) (hO : IsOpen O)
    (hg : ∀ x ∈ frontier Ω, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω x)
    {f : ℕ → E → ℝ} {g : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) (closure Ω ∩ O))
    (hfg : ∀ x ∈ closure Ω ∩ O, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hDG : ∀ K : Set E, IsCompact K → K ⊆ closure Ω ∩ O →
      TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) (closure Ω ∩ O)) G atTop K) :
    ContDiffOn ℝ 1 g (closure Ω ∩ O) ∧ ContinuousOn G (closure Ω ∩ O) ∧
      ∀ x ∈ closure Ω ∩ O, HasFDerivWithinAt g (G x) (closure Ω ∩ O) x := by
  have hu := (BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hg).inter hO
  have hlocal (x : E) (hx : x ∈ closure Ω ∩ O) :
      ContinuousWithinAt G (closure Ω ∩ O) x ∧
      HasFDerivWithinAt g (G x) (closure Ω ∩ O) x := by
    obtain ⟨T,S,hT,hTi,hSc,hS,_hu,hpoint,hsub,hnhds⟩ :=
      BoundaryGeometry.C2_closed_domain_compact_convex_chart hΩ hg hx.1 hO hx.2
    have hKc : IsCompact (T '' S) := hSc.image T.continuous
    have hconv := hDG (T '' S) hKc hsub
    have hGc : ContinuousOn G (T '' S) := hconv.continuousOn
      (Eventually.of_forall (fun n =>
        ((hf n).continuousOn_fderivWithin hu (by norm_num)).mono hsub)).frequently
    have hn : T '' S ∈ 𝓝[closure Ω ∩ O] x :=
      (nhdsWithin_mono x inter_subset_left) hnhds
    have hh := RadialPower.SignedGreen.chart_uniform_derivative_limit hSc hS T hT
      (hTi.differentiable one_ne_zero)
      (fun n y hy => ((hf n).differentiableOn (by norm_num) y (hsub hy)).hasFDerivWithinAt.mono hsub)
      (fun y hy => hfg y (hsub hy)) hconv hGc hpoint
    exact ⟨(hGc x hpoint).mono_of_mem_nhdsWithin hn,hh.mono_of_mem_nhdsWithin hn⟩
  have hGc : ContinuousOn G (closure Ω ∩ O) := fun x hx => (hlocal x hx).1
  have hdg : ∀ x ∈ closure Ω ∩ O, HasFDerivWithinAt g (G x) (closure Ω ∩ O) x :=
    fun x hx => (hlocal x hx).2
  refine ⟨?_,hGc,hdg⟩
  rw [show (1 : ℕ∞ω) = 0+1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
  exact ⟨by norm_num,G,contDiffOn_zero.mpr hGc,hdg⟩

end PlanarArxiv.Concentration
