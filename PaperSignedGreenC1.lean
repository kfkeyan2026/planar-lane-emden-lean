import PaperSignedGreenValues
import PaperContinuousDirichletRegularity
import PaperClosureGradientExtension
import LinearPoissonC1Regularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear RadialPower.SignedGreen
local notation "E" => PlanarPDE.Plane

/-- For a continuous source, the essential bound is an actual bound on any
open subset. This uses full support of planar Lebesgue measure. -/
theorem continuous_source_abs_bound_open {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContinuousOn f U) {M : ℝ}
    (hb : ∀ᵐx ∂volume.restrict U,|f x|≤M) : ∀x∈U,|f x|≤M := by
  have he : (fun x => max |f x| M)=ᵐ[volume.restrict U] (fun _ => M) :=
    hb.mono (fun _ hx => max_eq_right hx)
  have hh := Measure.eqOn_open_of_ae_eq he hU (hf.abs.sup continuousOn_const)
    continuousOn_const
  exact fun x hx => max_eq_right_iff.mp (hh hx)

/-- Exterior essential-supremum decay of continuous sources becomes actual
uniform decay on each compact set away from the finitely many centers. -/
theorem signed_source_compact_pointwise_decay {I : Type*} [Finite I]
    {Ω : Set E} (hΩ : IsOpen Ω) (ξ : I → E)
    (f : ℕ → E → ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict Ω))
    (hfc : ∀n,ContinuousOn (f n) (closure Ω))
    (hsmall : ∀r : ℝ,0<r → Tendsto
      (fun n => (eLpNorm (f n) ∞
        (volume.restrict (Ω \ ⋃i,ball (ξ i) r))).toReal) atTop (𝓝 0))
    {T : Set E} (hTc : IsClosed T) (hξT : ∀i,ξ i∉T) :
    ∀ε>0,∀ᶠn in atTop,∀x∈Ω∩T,|f n x|<ε := by
  have hF : IsCompact (range ξ) := (finite_range ξ).isCompact
  obtain ⟨r,hr,hsep⟩ := hF.exists_cthickening_subset_open hTc.isOpen_compl
    (by rintro _ ⟨i,rfl⟩; exact hξT i)
  let U : Set E := Ω \ ⋃i,closedBall (ξ i) r
  let V : Set E := Ω \ ⋃i,ball (ξ i) r
  have hU : IsOpen U := hΩ.inter (isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)).isOpen_compl
  have hUV : U ⊆ V := by
    intro x hx
    refine ⟨hx.1,?_⟩
    rintro hi
    obtain ⟨i,hi⟩ := mem_iUnion.mp hi
    exact hx.2 (mem_iUnion.mpr ⟨i,ball_subset_closedBall hi⟩)
  have hTU : Ω∩T ⊆ U := by
    intro x hx
    refine ⟨hx.1,?_⟩
    rintro hi
    obtain ⟨i,hi⟩ := mem_iUnion.mp hi
    exact hsep (closedBall_subset_cthickening (mem_range_self i) r hi) hx.2
  have hfV (n : ℕ) : MemLp (f n) ∞ (volume.restrict V) :=
    (hf n).mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
  intro ε hε
  filter_upwards [(hsmall r hr).eventually (gt_mem_nhds hε)] with n hn x hx
  have hb := continuous_source_abs_bound_open hU
    ((hfc n).mono (fun _ hy => subset_closure hy.1))
    (ae_restrict_of_ae_restrict_of_subset hUV (memLp_top_ae_abs_bound (hfV n))) x (hTU hx)
  exact hb.trans_lt hn

/-- The signed-source C1 conclusion needed for the actual projected system.
Source C1 regularity is used only to derive the literal classical Poisson
equation; closed C1 regularity of the unknown is a consequence, not an input.
The conclusion uses the true derivative within the original closure. -/
theorem signed_continuous_dirichlet_C1 {I : Type*} [Finite I]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ : I → E) (hξΩ : ∀i,ξ i∈Ω)
    (f P : ℕ → E → ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict Ω))
    (hfc : ∀n,ContinuousOn (f n) (closure Ω))
    (hf1 : ∀n,ContDiffOn ℝ 1 (f n) Ω)
    {C : ℝ} (hmass : ∀n,(∫y in Ω,|f n y|) ≤ C)
    (hweak : ∀ψ : E → ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n => ∫y in Ω,ψ y*f n y) atTop (𝓝 0))
    (hsmall : ∀r : ℝ,0<r → Tendsto
      (fun n => (eLpNorm (f n) ∞
        (volume.restrict (Ω \ ⋃i,ball (ξ i) r))).toReal) atTop (𝓝 0))
    (hP : ∀n,IsH01Poisson Ω (f n) (P n))
    (hPc : ∀n,ContinuousOn (P n) (closure Ω)) :
    (∀n,ContDiffOn ℝ 1 (P n) (closure Ω) ∧ EqOn (P n) (fun _=>0) (frontier Ω)) ∧
    ∀K : Set E,IsClosed K → K ⊆ closure Ω → (∀i,ξ i∉K) →
      ∀ε>0,∀ᶠn in atTop,∀x∈K,|P n x|+‖fderivWithin ℝ (P n) (closure Ω) x‖<ε := by
  have hreg n := continuous_forcing_weak_solution_C1 hΩ hb hg (hfc n) (hP n) (hPc n)
  have hclass n := isH01Poisson_C1_interior_classical hΩ hb (hP n)
    ((hreg n).1.mono subset_closure) (hf1 n)
  let O : Set E := (range ξ)ᶜ
  have hO : IsOpen O := (finite_range ξ).isClosed.isOpen_compl
  have hvalues (T : Set E) (hTc : IsCompact T) (hT : T ⊆ closure Ω∩O) :
      ∀ε>0,∀ᶠn in atTop,∀x∈T,|P n x|<ε :=
    signed_continuous_dirichlet_C0 hΩ hb hg ξ hξΩ f P hf hfc hmass hweak hsmall hP hPc
      hTc.isClosed (fun _ hx => (hT hx).1) (fun i hi => (hT hi).2 (mem_range_self i))
  have hinterior (T : Set E) (hTc : IsCompact T) (hT : T ⊆ closure Ω∩O) :
      ∀ε>0,∀ᶠn in atTop,∀x∈Ω∩T,‖fderiv ℝ (P n) x‖<ε := by
    apply Concentration.compact_closure_gradient_decay hΩ hO (fun x hx => hg x hx.1)
      P (fun n => (hPc n).mono inter_subset_left)
      (fun n x hx => (hclass n).1.contDiffAt (hΩ.mem_nhds hx.1))
      (fun n x hx => (hreg n).2 hx.1) hvalues ?_ hTc hT
    intro S hSc hS ε hε
    filter_upwards [signed_source_compact_pointwise_decay hΩ ξ f hf hfc hsmall hSc.isClosed
      (fun i hi => (hS hi).2 (mem_range_self i)) ε hε] with n hn x hx
    simpa only [←(hclass n).2 x hx.1,abs_neg] using hn x hx
  have hUD := BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hg
  refine ⟨hreg,?_⟩
  intro K hKc hK hξK ε hε
  have hK' : K ⊆ closure Ω∩O := by
    intro x hx
    refine ⟨hK hx,?_⟩
    rintro ⟨i,rfl⟩
    exact hξK i hx
  have hgrad := Concentration.compact_continuous_gradient_extension_decay hO P
    (fun n x => fderivWithin ℝ (P n) (closure Ω) x)
    (fun n => ((hreg n).1.continuousOn_fderivWithin hUD (by norm_num)).mono inter_subset_left)
    (fun n x hx => fderivWithin_of_mem_nhds
      (mem_of_superset (hΩ.mem_nhds hx.1) subset_closure))
    hinterior (hb.isCompact_closure.of_isClosed_subset hKc hK) hK' (ε/2) (half_pos hε)
  filter_upwards [hvalues K (hb.isCompact_closure.of_isClosed_subset hKc hK) hK'
    (ε/2) (half_pos hε),hgrad] with n hn hg' x hx
  linarith [hn x hx,hg' x hx]

end PlanarArxiv.Construction
