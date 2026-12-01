import ProjectionClassicalRepresentatives
import ProjectionWeakVariationalPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Changing only the representative preserves the actual weak gradient. -/
def witnessOfAE {Ω : Set Plane} {u v : Plane → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (ha : u =ᵐ[volume.restrict Ω] v) :
    DeGiorgi.MemW1pWitness 2 v Ω where
  memLp := (memLp_congr_ae ha).mp w.memLp
  weakGrad := w.weakGrad
  weakGrad_component_memLp := w.weakGrad_component_memLp
  isWeakGrad := fun j => weakPartial_congr_ae (w.isWeakGrad j) ha EventuallyEq.rfl

/-- Actual zero-trace approximation, rather than a boundary label, is
preserved under equality almost everywhere on the original domain. -/
theorem memH01_of_ae {Ω : Set Plane} {u v : Plane → ℝ}
    (hu : DeGiorgi.MemH01 u Ω) (ha : u =ᵐ[volume.restrict Ω] v) :
    DeGiorgi.MemH01 v Ω := by
  obtain ⟨_,w,φ,hs,hc,ht,hfun,hgrad⟩ := hu
  let wv := witnessOfAE w ha
  refine ⟨wv.memW1p,wv,φ,hs,hc,ht,?_,hgrad⟩
  have he : (fun n => eLpNorm (fun x => φ n x-v x) 2 (volume.restrict Ω)) =
      (fun n => eLpNorm (fun x => φ n x-u x) 2 (volume.restrict Ω)) := by
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [ha] with x hx
    rw [hx]
  rw [he]
  exact hfun

/-- The full variational equation is invariant under replacing a solution
by any genuinely a.e. equal representative, with arbitrary input witnesses. -/
theorem IsH01Poisson.congr_ae {Ω : Set Plane} {f u v : Plane → ℝ}
    (hu : IsH01Poisson Ω f u) (ha : u =ᵐ[volume.restrict Ω] v) :
    IsH01Poisson Ω f v := by
  refine ⟨memH01_of_ae hu.1 ha,?_⟩
  intro w φ hφ wφ
  exact hu.2 (witnessOfAE w ha.symm) φ hφ wφ

end RadialPower.ProjectionWeak
