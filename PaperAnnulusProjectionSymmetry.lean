import PaperAnnulusPoissonSymmetry
import PaperAnnulusFamilyMatching

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology BigOperators
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarPDE.AnnulusNonuniqueness
open RadialPower.Geometric RadialPower.Residual RadialPower.ProjectionWeak RadialPower.SignedGreen
open PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane

theorem weak_solutions_isometric (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region)
    {f g u v:E→ℝ} (hf:ContinuousOn f (closure D.region)) (hg':ContinuousOn g (closure D.region))
    (hu:ContinuousOn u (closure D.region)) (hv:ContinuousOn v (closure D.region))
    (hfg:EqOn (g∘e) f D.region) (hP:IsH01Poisson D.region g v) (hQ:IsH01Poisson D.region f u):
    EqOn (v∘e) u (closure D.region):=by
  have hvc:=hv.comp e.continuous.continuousOn (symmetry_closure_maps e he)
  exact continuous_dirichlet_representatives_unique D.isOpen (D.compact.isBounded.subset subset_closure)
    (poisson_isometry D hg e he hf hg' hvc hv hfg (fun _ _=>rfl) hP) hQ hvc hu

theorem cells_isometric {N:ℕ} {p κ:ℝ} (hp:1<p) (hq:1<κ*p)
    {ξ ζ:Fin N→E} {z w:Fin N→ℝ×ℝ} (e:E≃ₗᵢ[ℝ]E) (σ:Equiv.Perm (Fin N))
    (hc:∀i,ζ i=e (ξ (σ i))) (hw:∀i,w i=z (σ i)) (i:Fin N) (x:E):
    matchedCellU p κ hp hq ζ w i (e x)=matchedCellU p κ hp hq ξ z (σ i) x ∧
      matchedCellV p κ hp hq ζ w i (e x)=matchedCellV p κ hp hq ξ z (σ i) x:=by
  have h:w=z∘σ:=funext hw
  subst w
  simp only [matchedCellU,matchedCellV,hc,Function.comp_apply,←e.map_sub,e.norm_map,and_self]

theorem actual_projections_isometric {N:ℕ} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (e:E≃ₗᵢ[ℝ]E)
    (he:∀x,x∈D.region↔e x∈D.region) (σ:Equiv.Perm (Fin N))
    {p κ:ℝ} (hp:1<p) (hq:1<κ*p) {ξ ζ:Fin N→E} {z w:Fin N→ℝ×ℝ}
    (hc:∀i,ζ i=e (ξ (σ i))) (hw:∀i,w i=z (σ i))
    {U V U' V':Fin N→E→ℝ}:
    let hb:=D.compact.isBounded.subset subset_closure
    ActualProjectionSpec D.isOpen hb hg p κ hp hq ξ z U V→
    ActualProjectionSpec D.isOpen hb hg p κ hp hq ζ w U' V'→
    ∀i,EqOn ((matchedProjectionU D.isOpen hb hg p κ hp hq ζ w U' i)∘e)
      (matchedProjectionU D.isOpen hb hg p κ hp hq ξ z U (σ i)) (closure D.region) ∧
      EqOn ((matchedProjectionV D.isOpen hb hg p κ hp hq ζ w V' i)∘e)
      (matchedProjectionV D.isOpen hb hg p κ hp hq ξ z V (σ i)) (closure D.region):=by
  intro hb h h' i
  have h₁:=h (σ i)
  have h₂:=h' i
  have hx:=matched_cells_contDiff_two p κ hp hq ξ z (σ i)
  have hy:=matched_cells_contDiff_two p κ hp hq ζ w i
  constructor
  · apply weak_solutions_isometric D hg e he
      ((hx.2.continuous.max continuous_const).rpow_const (fun _=>Or.inr (by linarith))).continuousOn
      ((hy.2.continuous.max continuous_const).rpow_const (fun _=>Or.inr (by linarith))).continuousOn
      h₁.2.2.1.continuousOn h₂.2.2.1.continuousOn _ h₂.1 h₁.1
    intro x _
    dsimp only [Function.comp_apply]
    rw [(cells_isometric hp hq e σ hc hw i x).2]
  · apply weak_solutions_isometric D hg e he
      ((hx.1.continuous.max continuous_const).rpow_const (fun _=>Or.inr (by linarith))).continuousOn
      ((hy.1.continuous.max continuous_const).rpow_const (fun _=>Or.inr (by linarith))).continuousOn
      h₁.2.2.2.1.continuousOn h₂.2.2.2.1.continuousOn _ h₂.2.1 h₁.2.1
    intro x _
    dsimp only [Function.comp_apply]
    rw [(cells_isometric hp hq e σ hc hw i x).1]

end PlanarArxiv.AnnularGreen
