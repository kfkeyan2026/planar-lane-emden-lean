import PaperClosedDirichletGraph
import LinearActualWeightContinuity

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section
open PlanarPDE.NormalizedBoundary

open Set
open scoped Topology BoundedContinuousFunction

namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear

open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem dirichlet_family_closed_continuous {T : Type*} [TopologicalSpace T]
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (f u : T → Plane → ℝ)
    (hf : Continuous (fun z : T × Plane => f z.1 z.2))
    (hu : ∀ t, ContinuousOn (u t) (closure Ω))
    (hP : ∀ t, IsH01Poisson Ω (f t) (u t)) :
    ∃ U : T → closure Ω →ᵇ ℝ,
      Continuous U ∧ ∀ t (x : closure Ω), U t x = u t x := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨G, _hGc, hG⟩ :=
    exists_compact_dirichlet_operator_graph hΩ hb hgraph
  let fhat : T → closure Ω →ᵇ ℝ := fun t =>
    BoundedContinuousFunction.mkOfCompact
      (⟨fun x : closure Ω => f t x,
        hf.comp (continuous_const.prodMk continuous_subtype_val)⟩ :
        C(closure Ω, ℝ))
  have hfhat : Continuous fhat := by
    apply closed_family_continuous
    change Continuous (fun z : T × closure Ω => f z.1 z.2)
    have hm : Continuous (fun z : T × closure Ω => (z.1, (z.2 : Plane))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    simpa only [Function.comp_def] using hf.comp hm
  refine ⟨fun t => G (fhat t), G.continuous.comp hfhat, ?_⟩
  intro t x
  have he : ∀ y : closure Ω, u t y = G (fhat t) y :=
    (hG (fhat t) (f t) (u t) (fun _ _ => rfl) (hu t)).mpr (hP t)
  exact (he x).symm

end PlanarArxiv.Construction
