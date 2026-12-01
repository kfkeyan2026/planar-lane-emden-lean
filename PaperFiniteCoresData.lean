import PaperFiniteCoresGeometry
import PaperFiniteCoresCritical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The actual output of Proposition 5.16. Its finite energy measures,
configuration, core profiles and exterior limits all belong to one
and the same sequence. No further extraction is hidden in `entry`. -/
structure QuantizedFiniteCores (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q:ℕ→ℝ) (hp:∀n,0<p n) (hq:∀n,0<q n)
    (Z:∀n,Solution D (p n) (q n)) (k₀ k₁:ℝ) where
  atoms : EnergyAtoms D p q hp hq Z
  nonempty : atoms.points.Nonempty
  quantized : ∀a∈atoms.points,atoms.weightV a=8*Real.pi*Real.exp 1 ∧
    atoms.weightU a=8*Real.pi*Real.exp 1
  energy_limit : Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop
    (𝓝 (8*Real.pi*Real.exp 1*(atoms.points.card:ℝ)))
  balance : ∀a∈atoms.points,DeGiorgi.smoothGradField (Perron.robinValue D hg) a =
    (2:ℝ) • ∑b∈atoms.points.erase a,DeGiorgi.smoothGradField (fun x=>Perron.green D hg x b) a
  critical : ∃a:Fin atoms.points.card→Plane,Function.Injective a ∧ (∀i,a i∈D.region) ∧
    (∀x:closure D.region,x∈atoms.points↔∃i,a i=x) ∧
    ∀i,DeGiorgi.smoothGradField (fun x=>actualInteractionEnergy D hg (Function.update a i x)) (a i)=0
  entry : ∀ρ:ℝ,0<ρ→(∀a∈atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)→
    (∀a∈atoms.points,∀b∈atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))→
    ∀ξ:closure D.region→ℕ→Plane,
    (∀ᶠn in atTop,∀a∈atoms.points,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))→
    MulticoreEntry D hg p q Z atoms.points ξ ρ k₀ k₁

theorem QuantizedFiniteCores.atomic_measures {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {hp:∀n,0<p n} {hq:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁:ℝ} (Q:QuantizedFiniteCores D hg p q hp hq Z k₀ k₁) :
    (Q.atoms.measureV:Measure (closure D.region))=
      ∑a∈Q.atoms.points,ENNReal.ofReal (8*Real.pi*Real.exp 1) • Measure.dirac a ∧
    (Q.atoms.measureU:Measure (closure D.region))=
      ∑a∈Q.atoms.points,ENNReal.ofReal (8*Real.pi*Real.exp 1) • Measure.dirac a := by
  constructor
  · rw [Q.atoms.atomicV]
    exact Finset.sum_congr rfl (fun a ha=>by rw [(Q.quantized a ha).1])
  · rw [Q.atoms.atomicU]
    exact Finset.sum_congr rfl (fun a ha=>by rw [(Q.quantized a ha).2])

theorem QuantizedFiniteCores.core_description_exists {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {hp:∀n,0<p n} {hq:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁:ℝ} (Q:QuantizedFiniteCores D hg p q hp hq Z k₀ k₁) :
    ∃ρ>0,∃ξ:closure D.region→ℕ→Plane,
      (∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region) ∧
      (∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
        Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ))) ∧
      (∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
        IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n)) ∧
      MulticoreEntry D hg p q Z Q.atoms.points ξ ρ k₀ k₁ := by
  obtain ⟨ρ,hρ,hball,hsep⟩ := finite_cores_eight_radius D Q.atoms.points Q.atoms.inside
  obtain ⟨ξ,hξ⟩ := finite_cores_peak_selection Z Q.atoms.points hρ hball
  exact ⟨ρ,hρ,ξ,hball,hsep,hξ,Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hξ a ha n))⟩

/-- Testing the quantized measures against one fixes the number of cores
for every extracted configuration whenever the original energy has the
specified integer limit. -/
theorem QuantizedFiniteCores.card_of_energy_limit {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {hp:∀n,0<p n} {hq:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁:ℝ} (Q:QuantizedFiniteCores D hg p q hp hq Z k₀ k₁)
    {N:ℕ} (hE:Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop
      (𝓝 (8*Real.pi*Real.exp 1*(N:ℝ)))) : Q.atoms.points.card=N := by
  have he := tendsto_nhds_unique Q.energy_limit hE
  have hc : (8*Real.pi*Real.exp 1:ℝ)≠0 := by positivity
  have hh := mul_left_cancel₀ hc he
  exact_mod_cast hh

end PlanarArxiv.Multicore
