import LocalDefectExactIdentity
import LocalDefectRatioLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The sequential conclusion of the original Appendix B proposition, for
actual positive PDE solutions and the literal local masses and defects. -/
theorem actual_local_defect_ratio_limit {D : PlanarPDE.Domain}
    {p q ρ δ A B : ℕ → ℝ} {ξ : ℕ → E}
    (s : ∀ n,PlanarPDE.Solution D (p n) (q n))
    (hp : ∀ n,0<p n) (hq : ∀ n,0<q n)
    (hρ : ∀ n,0<ρ n) (hδ : ∀ n,0<δ n)
    (hA : ∀ n,0<A n) (hB : ∀ n,0<B n)
    (hball : ∀ n,closedBall (ξ n) (ρ n) ⊆ D.region)
    (hbalU : ∀ n,(δ n)^2*q n*(B n)^(p n)/A n=1)
    (hbalV : ∀ n,(δ n)^2*p n*(A n)^(q n)/B n=1) :
    let U := fun n (y : E) => q n*((s n).u (ξ n+δ n • y)/A n-1)
    let V := fun n (y : E) => p n*((s n).v (ξ n+δ n • y)/B n-1)
    let f := fun n (y : E) => (1+V n y/p n)^(p n)
    let g := fun n (y : E) => (1+U n y/q n)^(q n)
    let a := fun n => (∫ y in ball (0 : E) (ρ n/δ n),f n y)/(2*Real.pi)
    let b := fun n => (∫ y in ball (0 : E) (ρ n/δ n),g n y)/(2*Real.pi)
    let L := fun n => Real.log (1/δ n)
    let Eu := fun n => q n/A n*
      ((∫ θ in -Real.pi..Real.pi,(s n).u (physicalCircle (ξ n) (ρ n) θ))/(2*Real.pi))-
      U n 0+a n*Real.log (ρ n)-
      (∫ y in ball (0 : E) (ρ n/δ n),Real.log ‖y‖*f n y)/(2*Real.pi)
    let Ev := fun n => p n/B n*
      ((∫ θ in -Real.pi..Real.pi,(s n).v (physicalCircle (ξ n) (ρ n) θ))/(2*Real.pi))-
      V n 0+b n*Real.log (ρ n)-
      (∫ y in ball (0 : E) (ρ n/δ n),Real.log ‖y‖*g n y)/(2*Real.pi)
    ∀ a₀ b₀ : ℝ,0<a₀ → 0<b₀ → Tendsto L atTop atTop →
      Tendsto a atTop (𝓝 a₀) → Tendsto b atTop (𝓝 b₀) →
      Tendsto (fun n => Eu n/L n) atTop (𝓝 0) →
      Tendsto (fun n => Ev n/L n) atTop (𝓝 0) →
      Tendsto (fun n => q n/p n) atTop (𝓝 (a₀/b₀)) := by
  dsimp only
  intro a₀ b₀ _ha₀ hb₀ hL ha hb hEu hEv
  apply ratio_limit_of_exact_defects (hL := hL) (ha := ha) (hb := hb)
    (hb₀ := hb₀.ne') (hEu := hEu) (hEv := hEv)
  · intro n
    obtain ⟨_,_,_,_,_,_,h,_⟩ := exact_local_defects (s n) (hp n) (hq n)
      (hρ n) (hδ n) (hA n) (hB n) (hball n) (hbalU n) (hbalV n)
    exact h
  · intro n
    obtain ⟨_,_,_,_,_,_,_,h⟩ := exact_local_defects (s n) (hp n) (hq n)
      (hρ n) (hδ n) (hA n) (hB n) (hball n) (hbalU n) (hbalV n)
    exact h

end RadialPower.LocalDefects
